<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The 27 formalized partial statements use zero custom Lean axioms, given cited classical background results, one named external computer check, and intermediate steps of this paper's own proof (all listed below).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked the 27 formalized partial statements under their explicit hypotheses. | Passed |
| nanoda | An independent kernel checked the exported proofs of those statements. | Passed |
| Comparator | The proved theorems match the Lean statements in the comparison file. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_charged_particle_optics_five_laws/
<!-- LIVE-LINKS-END -->

# Scherzer's (1936) Blur of Round Electron Lenses Has a Hard 3D Floor Set by Field Strength and Bore Size

Copyright (C) Dave Goel 2026–now. All rights reserved.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_charged_particle_optics_five_laws).

Theorem numbers as in version 1 of the paper.

In version 1 of the paper, Lemma 2.1 is the cylindrical multipole kernel lemma of Section 2, Theorems 3.1 and 3.2 are the magnetic and electrostatic round-lens laws (Law 1) of Section 3, and Theorems 4.1, 5.1, 6.1, and 7.1 are Laws 2–5 of Sections 4–7.

Dave Goel

## What is proved

This Lean 4 formalization proves 27 compared statements covering parts of all seven main results of the paper — Lemma 2.1 and Theorems 3.1, 3.2, 4.1, 5.1, 6.1, and 7.1 — together with 37 supporting library theorems and 6 concrete compiled witnesses, using zero custom Lean axioms. Laws 1 to 4 are stated for real and complex functions, `2 × 2` matrices, derivatives, and Lebesgue/interval integrals in Mathlib; Law 5 is stated for real numbers representing the pupil integrals, with algebraic parts of its analytical reductions proved in `ChargedParticleOptics/Law5.lean`.

Among the 27 compared statements: three (`law1_large_bore_scaling`, `law3_round_beam_nogo`, `law4_relativistic_crossover`) are pure algebraic, change-of-variables, or pointwise matrix inequalities; four (`law1_universal_floors_finite_image`, `law1E_picht_floor_finite_image`, `law2_universal_loewner_floor`, `law2_unshielded_working_distance`) use only paraxial ODEs and 1D axial field ceilings (taking the paper's axial aberration integral definitions as inputs); one (`law3_breakdown_length_floor`) takes no paraxial ODE and assumes `g_E ≤ E_br / R_c` and `vᵀ C_c v ≤ 0` for some `v ≠ 0` (taking the `CcExBMatrix` integral definition as input); eight (`law1_universal_floors_collimation`, `law1_clear_bore_excess`, `law1_harnack_tretner_collimation`, `law1_immersed_unipolar_monotone`, `law2_dirichlet_matrix_identity`, `law3_chromatic_identity`, `law4_octupole_flux_quantum_ceiling`, `law4_hexapole_ceiling`) also assume collimation convergence and boundary decay, comparison ray `(zbar, hbar)`, Lemma 2.1 gradient/Harnack bounds, sensitivity ODEs (`hodeXd`), or reduced aberration integrals (`deltaCsOct`, `deltaCsHex`) with beam-clearance bounds; and the remaining eleven additionally assume `UnitMultipoleKernel` (Lemma 2.1(i), Step 3) or cited Bessel bounds, one external computer check, or further intermediate steps of the paper's proofs, all listed below.

| Result | Declaration in `ChargedParticleOptics` | Scope |
| --- | --- | --- |
| Lemma 2.1(ii) | `lemma0_solenoid_bipolar_bounds` | Solenoid convolution bounds on `K_R * b0` and `K'_R * b0` (bipolar wall field) for any `UnitMultipoleKernel` (that `K'_R * b0` is the derivative of `K_R * b0` is not stated in Lean) |
| Lemma 2.1(ii) | `lemma0_solenoid_unipolar_gradient_bound` | Unipolar solenoid convolution bound on `K'_R * b0` for nonnegative bounded wall field (sharpness not proved; that `K'_R * b0` is the derivative of `K_R * b0` is not stated in Lean) |
| Lemma 2.1(ii) | `lemma0_multipole_bounds` | Complex multipole (`m ≥ 1`) pointwise convolution bounds on `R^{-(m-1)} (K_R * bm)` and `R^{-(m-1)} (K'_R * bm)` for any `UnitMultipoleKernel` |
| Lemma 2.1(iii) | `lemma0_harnack_bound` | Single-polarity Harnack convolution ratio bound `abs((K'_R * b0)/(K_R * b0)) ≤ j1 / R` given `abs(K') ≤ j1 K` and a continuity/positivity point `s0` |
| Lemma 2.1(iv) | `lemma0_parseval_and_bore_energy` | Parseval wall-coercivity and bore-energy coercivity across `m = 0` and `2 ≤ m ≤ M` from Bessel integrands and Watson bounds |
| Theorem 3.1(iii) | `law1_universal_floors_finite_image` | Universal `C_c` and `C_s` floors, one-parameter Pareto family, two upper bounds on `b*`, three-term envelope, and product floor for finite real imaging |
| Theorem 3.1(iii) | `law1_universal_floors_collimation` | Collimation (`abs(M) = ∞`) universal `C_c`, `C_s`, Pareto family, three-term envelope, and product floor given `CcRound`/`CsRound` limits and boundary decay (own steps) |
| Theorem 3.1(iv) | `law1_clear_bore_excess` | Finite-image bipolar ramp domination, Sturm ordering `zbar ≤ z_i`, strict excesses `Φ_c > π/4` and `Φ_s > 5π/128`, and `C_c, C_s` floors given `abs(κ) ≤ kmax`, `abs(κ(z_o)) ≤ η kmax` (`0 ≤ η < 1`), `abs(κ') ≤ c_g kmax/R`, and comparison ray `(zbar, hbar)` (own steps) |
| Theorem 3.1(iv) | `law1_large_bore_scaling` | Change-of-variables `sqrt(Λ / c_g)` integral rescaling identity at `η = 0` for any continuous `y'` given `c_g s1² ≤ Λ` |
| Theorem 3.1(v) | `law1_harnack_tretner_collimation` | Crossover-independent Harnack–Tretner geometric floor `C_c ≥ R / (2 j01)` for a collimated outgoing beam given `abs(κ') ≤ (j01/R) abs(κ)`, `(h')² + κ² h² → 0`, and `CcRound → Cc` (own steps) |
| Theorem 3.1(v) | `law1_immersed_unipolar_monotone` | Strict excess `Φ_imm > π/4` and closed-form monotone immersed unipolar collimation floors given `0 < κ ≤ kmax`, `abs(κ') ≤ (j01/R) κ`, `CcRound`/`CsRound` limits, and boundary decay (own steps) |
| Theorem 3.2(ii) | `law1E_picht_floor_finite_image` | Relativistic electrostatic Picht chromatic floor with `π/4` factor at both ends for finite real imaging (bore radius `R` and collimation not in this statement) |
| Theorem 4.1(i) | `law2_dirichlet_matrix_identity` | Symmetric positive-definite identity `-(1/2) X'(z_i)ᵀ Xdot(z_i) = CcMagMatrix` given momentum-sensitivity ODE `hodeXd` (own step) |
| Theorem 4.1(iii) | `law2_universal_loewner_floor` | Universal 3D bore-saturation Loewner floor `C_c ⪰ (π / (8 sqrt(Λ_max))) (I_2 + M^{-1} M^{-T})` |
| Theorem 4.1(ii) | `law2_unshielded_working_distance` | Unshielded working-distance Loewner floor on disjoint object and image drifts for `0 < Λ_wd`, given `sqrt(Λ_wd) d_o ≤ π/2`, `sqrt(Λ_wd) d_i ≤ π/2`, and residual field bound `≤ Λ_wd` on both drifts |
| Theorem 5.1(i) | `law3_chromatic_identity` | Crossed-field identity `-(p₀ v₀ / 2) X'(z_i)ᵀ X_d(z_i) = CcExBMatrix` given relativistic energy-sensitivity ODE `hodeXd` (own step) |
| Theorem 5.1(ii) | `law3_round_beam_nogo` | Pointwise `2 × 2` trace inequality `-abs(q) g_E (λ₁ - λ₂) ≤ tr(Xᵀ (q D_E) X)` |
| Theorem 5.1(ii) | `law3_kelman_yavor_achromat` | Given a positive Dirichlet eigenpair `(λ₁, u)` of `-u'' = λ₁ sin(2π z / L) u` with `u'(0) > 0` and `u'(L) < 0`, constructs diagonal `X` with `X(0) = X(L) = 0`, `X'(0) = I_2`, `det(X) > 0` on `(0, L)`, and `CcExBMatrix = 0` (no magnetic quadrupole appears, and that `X` solves the ray equation is not stated) |
| Theorem 5.1(iii) | `law3_breakdown_length_floor` | Relativistic breakdown-length floor `E_br L² / R_c ≥ π² (m c² / e) γ₀ (γ₀² - 1) = π² γ₀² p₀ v₀ / abs(q)` given `g_E ≤ E_br / R_c` and `vᵀ C_c v ≤ 0` for some `v ≠ 0` (no paraxial ODE assumed) |
| Theorem 5.1(iv) | `law3_stored_energy_floor` | Finite-energy electric stored-energy lower bound given the 2D vector-norm `H₀¹ ↪ L⁴` Sobolev hypothesis (`hSob`, unconstrained `K0 > 0`) and physical-space bore-energy coercivity (`hUE_bore`) |
| Theorem 6.1(i)(a) | `law4_octupole_flux_quantum_ceiling` | Octupole flux-quantum wave-aberration ceiling `abs(ΔW_4) / λ_dB ≤ (3/64) B_sat R_c L_c / (h / (2 e))` given `norm(o) ≤ B_sat / R_c³` and beam clearance `‖α_max (u_p e^{iφ} + u_m e^{-iφ})‖ ≤ R_c` for all `φ` |
| Theorem 6.1(i)(b) | `law4_octupole_chromatic_penalty` | Global chromatic-octupole Sobolev and `L^∞` penalty bounding `abs(ΔC_s^{oct})` by `(tr C_c)²` for normal modes `u_p, u_m` defined from `X`, given the matrix Frobenius-norm `H₀¹ ↪ L⁴` Sobolev hypothesis (`hSob`, unconstrained `K0 > 0`) |
| Theorem 6.1(ii) | `law4_hexapole_ceiling` | Double-hexapole rigidity-squared and bore-independent ceilings for continuous `k₃` on `[0, L_h]` given beam clearance `h0 α_max ≤ R_c` |
| Theorem 6.1(ii) | `law4_relativistic_crossover` | Exact equality and strict-inequality crossover equivalences comparing octupole and double-hexapole ceilings |
| Theorem 7.1(ii) | `law5_spherical_floor_and_cSch_enclosure` | 17-digit enclosure `0.34226922000980791 ≤ c_Sch ≤ 0.34226922000980793` and spherical floor `σ_r ≥ c_Sch C_s^{1/4} λ_dB^{3/4}` given `Λ_probe ∈ [1.84503875455250748, 1.84503875455250760]`, `hσr_sq`, and `hspec` |
| Theorem 7.1(iii) | `law5_chromatic_floor` | Wave-optical chromatic floor `σ_r ≥ sqrt(abs(C_c) λ_dB σ_δ / π)` given diamagnetic lower bound `hσr_ge` and 2D Heisenberg inequality `1 ≤ gradNormSq * intQ2` (valid for complex static phase plates) |
| Theorem 7.1(iv) | `law5_magnetic_length_floors` | Momentum-cancelling magnetic-length chromatic floor (unconditional on spherical aberration) and conditional spherical magnetic-length floor given Law 1 and Law 5 floors |

## Explicit hypotheses: cited inputs, computer check, and paper steps not proved in Lean

No custom Lean axioms are declared. Every unproved assumption appears as an explicit typed hypothesis on the statement that uses it:

1. **Cited classical background results:** Watson (1944) modified-Bessel power-series lower bounds (the `I₀`, `I₁`, `I_m`, and `I_m'` lower-bound hypotheses) in Lemma 2.1(iv).
2. **One named external computer check:** In Theorem 7.1(ii) (`law5_spherical_floor_and_cSch_enclosure`), the paper's 166-interval exact-integer Bazley–Fox spectral enclosure `1.84503875455250748 ≤ Λ_probe ≤ 1.84503875455250760` (`hΛ_lo`, `hΛ_hi`) is supplied as explicit typed hypotheses (combining the external computer check with the paper's unformalized Step 2 infinite-dimensional operator-spectrum bridge to global `Λ_probe`). From this interval and Mathlib's 20-digit bounds on `π`, Lean proves `0.34226922000980791 ≤ c_Sch ≤ 0.34226922000980793` for `c_Sch = sqrt(Λ_probe) / (2 π)^{3/4}`.
3. **Intermediate steps of this paper's own proof passed as hypotheses (not proved in Lean):**
   - **3D wall-to-axis field and gradient ceilings:** Theorems 3.1–6.1 take 1D axial field and gradient ceilings (`|κ| ≤ kmax`, `|κ'| ≤ c_g kmax/R`, `|κ'| ≤ (j01/R)|κ|`, `g_E ≤ E_br/R_c`, `norm(o) ≤ B_sat/R_c³`, etc.) as explicit hypotheses rather than re-deriving them from 3D harmonic wall conditions inside each law module.
   - **Lemma 2.1:** The 3D Laplace PDE-to-convolution derivation (Part (i)); the kernel properties of Lemma 2.1(i), Step 3 (`UnitMultipoleKernel`), which the paper derives from Watson and Schoenberg, are assumed; that `K'_R * b0` is the derivative of `K_R * b0` (and likewise `K'_R * bm` of `K_R * bm`) is not stated in Lean; the Schoenberg kernel log-derivative bound `abs(K'(u)) ≤ j1 K(u)` (`hKerHarnack` in Part (iii)) and derivative-convolution bound `hK'_bound` (`lemma0_harnack_kernel_from_factorization`, library-only); and the cylindrical Plancherel wall/bore energy inequalities (`hWall_plancherel`, `hBore_plancherel` in Part (iv), restricted to finite multipole cutoff `M` and `L²` wall traces).
   - **Theorem 3.1:** Collimation `CcRound`/`CsRound` convergence and boundary-decay limits (`law1_universal_floors_collimation`, `law1_harnack_tretner_collimation`, `law1_immersed_unipolar_monotone`), the bipolar ramp comparison ray `(zbar, hbar)` (`law1_clear_bore_excess`), and the Lemma 2.1(ii)–(iii) gradient/Harnack ceilings `|κ'| ≤ c_g kmax/R` and `|κ'| ≤ (j01/R)|κ|` (`law1_clear_bore_excess`, `law1_harnack_tretner_finite_image`, `law1_harnack_tretner_collimation`, `law1_immersed_unipolar_monotone`).
   - **Theorem 4.1:** The momentum-differentiated sensitivity ODE `hodeXd` (`law2_dirichlet_matrix_identity`), and the Larmor-frame ODE hypothesis in library-only `law2_larmor_radial_inequality` (the compared Loewner theorems prove the radial inequality directly in the lab frame).
   - **Theorem 5.1:** The relativistic energy-sensitivity ODE `hodeXd` (`law3_chromatic_identity`, Part (i)); existence of the positive principal Dirichlet eigenpair `(λ₁, u)` of `-u'' = λ₁ sin(2π z / L) u` with `u'(0) > 0` and `u'(L) < 0` in `law3_kelman_yavor_achromat` (Part (ii); no magnetic quadrupole appears, and that `X` solves the ray equation is not stated); physical-space `m = 2` bore-energy coercivity `hUE_bore` and the 2D vector-norm `H₀¹ ↪ L⁴` Sobolev inequality `hSob` (combining the paper's uncited derivation of `CSob4 K0 = 3 / (64 K0⁴)` and reduction to `f = norm(x)`, with `K0 > 0` left unconstrained in Lean) in `law3_stored_energy_floor` (Part (iv)); and the varying-potential achromaticity inequality `hvar_achrom` in library-only `law3_varying_potential_floor`.
   - **Theorem 6.1:** Reduced aberration integral definitions `deltaCsOct` and `deltaCsHex`/`hexQuadForm` without paraxial ray ODE derivations, and in `law4_octupole_chromatic_penalty` (Part (i)(b)), the `2 × 2` matrix Frobenius-norm `H₀¹ ↪ L⁴` Sobolev inequality `hSob` (combining Theorem 5.1's uncited derivation of `CSob4 K0 = 3 / (64 K0⁴)` and Theorem 6.1 Step 2's reduction `f = norm_F(X)`, with `K0 > 0` left unconstrained in Lean).
   - **Theorem 7.1:** The real-pupil variational functional identity `hσr_sq` (Part (i)); the global spectral lower bound `hspec : sqrt(C_s / k₀³) Λ_probe ≤ (1 / k₀²) gradNormSq + intSph` (Part (ii)) and convexity hypothesis `hconv` in library-only `law5_quadratic_convexity_certification`; the diamagnetic lower bound `hσr_ge` and the 2D Heisenberg product inequality `1 ≤ gradNormSq * intQ2` (uncited in the paper and stated on untied nonnegative real variables `gradNormSq, intQ2`, Part (iii)); and the Law 1 / Law 5 floor hypotheses fed into `law5_magnetic_length_floors` (Part (iv)). Algebraic and finite-matrix parts of Theorem 7.1's reductions are proved in `ChargedParticleOptics/Law5.lean` (`comparator = no`).

## Scope omissions

The following parts of version 1 of the paper are not compared or not formalized in Lean: the 3D harmonic PDE uniqueness and vector-saturation strictness arguments of Lemma 2.1(i)–(ii); the identities and general lower envelope under collimation in Theorem 3.1(i) (finite real imaging only in `Law1.lean`); collimation, unipolar/Bessel `J_{1/4}` enhancements, and strict monotonicity of `Φ_c` and `Φ_s` in `Λ` in Theorem 3.1(iv) (the finite-image bipolar ramp theorem and integral rescaling are compared); collimation and clear-bore `Φ_c(Λ_E)` factor in Theorem 3.2(ii) (the ramp bound and value at `eps = 0` are library-only); shielded working-distance, symplectic magnification, and round-lens recovery in Theorem 4.1 (proved in `Law2.lean`, `comparator = no`), whereas sharpness of `π/8` in Theorem 4.1(iii), 2D stigmatic strictness (`Law2.lean` proves only two scalar inequalities), and the curved-axis remark are not formalized; the 3D harmonic potential positivity `U > 0`, peak-field ratio `2.8394`, and varying-potential deceleration derivation in Theorem 5.1 (a conditional varying-potential bound is in `Law3.lean`, `comparator = no`); the `tr C_c` floor following from the penalty in Theorem 6.1(i)(b) and discontinuous measurable `L^∞` hexapole profiles in Theorem 6.1(ii) (continuous profiles and equality characterization are proved in `Law4.lean`); infinite-dimensional operator-spectrum proofs, the interval for `μ*` and the two benchmark energies in Theorem 7.1(ii), and Gaussian pupil optimality in Theorem 7.1 (algebraic/finite-matrix counterparts are in `Law5.lean`, `comparator = no`); and illustrative figures, numerical tables, and physical remarks.

[Defs](ChargedParticleOptics/Defs.lean) holds all shared definitions in one file. [Examples](ChargedParticleOptics/Examples.lean) supplies 6 compiled non-vacuous witnesses. The [claim map](CLAIM_MAP.tsv) lists all 27 compared headline declarations, 37 supporting library theorems, and 6 compiled witnesses.

## How to verify

From this directory, with the pinned Lean 4 and Mathlib toolchain in `lean-toolchain` and `lake-manifest.json`, run:

```sh
scripts/check.sh
lake --no-cache comparator
lake --no-cache comparator --paranoid
```

Expected final line from `scripts/check.sh`:

```text
PASS Build, source scan and mapped declaration audit.
```

The first command verifies statement hashes, scans all Lean sources, builds `ChargedParticleOptics` and `RegistrySolution`, runs `PrintAxioms.lean`, and audits every mapped declaration in `CLAIM_MAP.tsv`. The remaining commands compare `RegistrySolution` against the 27 open theorem statements in [RegistryChallenge](RegistryChallenge.lean). Neither `ChargedParticleOptics` nor `RegistrySolution` imports `RegistryChallenge`.
