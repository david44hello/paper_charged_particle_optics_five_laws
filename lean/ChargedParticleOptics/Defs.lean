-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Definitions for the Five Laws of Charged-Particle Optics

All shared definitions, physical quantities, and classical background hypotheses used across
Lemma 2.1 and Theorems 3.1, 3.2, 4.1, 5.1, 6.1, and 7.1 of *Scherzer's (1936) Blur of Round Electron Lenses
Has a Hard 3D Floor Set by Field Strength and Bore Size*.

The comments above the compared theorems name all hypotheses. All other comments of the library,
also those at the head of a file, are short descriptions. They do not always repeat each
hypothesis. What is proved is the Lean statement below the comment.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Matrix

namespace ChargedParticleOptics

/-! ## Physical Constants and Relativistic Kinematics (§1.3) -/

/-- Larmor wavenumber `κ = e B / (2 p₀)` (Eq. `eq:Lambda_def`). -/
noncomputable def larmorWavenumber (e B p0 : ℝ) : ℝ := e * B / (2 * p0)

/-- Dimensionless bore-rigidity parameter `Λ = κ_max R` (Eq. `eq:Lambda_def`). -/
def boreRigidity (kmax R : ℝ) : ℝ := kmax * R

/-- Magnetic length at saturation `ℓ_mag(B_sat) = √(ħ / (e B_sat))`. -/
noncomputable def magneticLength (hbar e Bsat : ℝ) : ℝ := Real.sqrt (hbar / (e * Bsat))

/-- Magnetic flux quantum `Φ_{flux,0} = h / (2 e)`. -/
noncomputable def fluxQuantum (h e : ℝ) : ℝ := h / (2 * e)

/-- Relativistic kinetic potential `U* = U (1 + ε U)`, where `ε = e / (2 m c²)`. -/
def relPotential (eps U : ℝ) : ℝ := U * (1 + eps * U)

/-- Relativistic Lorentz factor `γ = 1 + 2 ε U`. -/
def lorentzFactor (eps U : ℝ) : ℝ := 1 + 2 * eps * U

/-- Quadrupole gradient magnitude `g = √(g₁² + g₂²)`. -/
noncomputable def quadrupoleStrength (g1 g2 : ℝ) : ℝ := Real.sqrt (g1 ^ 2 + g2 ^ 2)

/-- Maximum Larmor-frame restoring eigenvalue `Λ_max = κ_max² + 2 κ_max / R` (Eq. `eq:Lam_max_def`). -/
noncomputable def lambdaMax (kmax R : ℝ) : ℝ := kmax ^ 2 + 2 * kmax / R

/-- Relativistic electrostatic saturation wavenumber
`κ_{E,max} = (√(γ_min² + 2) / (4 U*_min)) E_br` (Theorem 3.2(ii)). -/
noncomputable def kappaEMax (eps Umin Ebr : ℝ) : ℝ :=
  Real.sqrt ((lorentzFactor eps Umin) ^ 2 + 2) / (4 * relPotential eps Umin) * Ebr

/-- Relativistic Picht potential `T_rel = ((γ² + 2) / (16 (U*)²)) (U')²`. -/
noncomputable def pichtPotential (eps U U' : ℝ) : ℝ :=
  ((lorentzFactor eps U) ^ 2 + 2) / (16 * (relPotential eps U) ^ 2) * U' ^ 2

/-! ## Lemma 2.1: 3D Harmonic Cylindrical Multipole Kernel (§2) -/

/-- Rescaled multipole kernel `K_{n,R}(z) = R⁻¹ K_n(z / R)`. -/
noncomputable def rescaledKernel (K : ℝ → ℝ) (R z : ℝ) : ℝ := R⁻¹ * K (z / R)

/-- Derivative of rescaled multipole kernel `K'_{n,R}(z) = R⁻² K'_n(z / R)`. -/
noncomputable def rescaledKernelDeriv (K' : ℝ → ℝ) (R z : ℝ) : ℝ := (R⁻¹) ^ 2 * K' (z / R)

/-- Real axial convolution `(K * f)(z) = ∫ s, K(z - s) f(s)`. -/
noncomputable def realConv (K f : ℝ → ℝ) (z : ℝ) : ℝ := ∫ s, K (z - s) * f s

/-- Complex axial convolution `(K * f)(z) = ∫ s, K(z - s) f(s)`. -/
noncomputable def complexConv (K : ℝ → ℝ) (f : ℝ → ℂ) (z : ℝ) : ℂ :=
  ∫ s, (K (z - s) : ℂ) * f s

/-- Classical Pólya frequency kernel properties of `K_n` (Watson 1944 Weierstrass product for `I_n`
and Schoenberg 1951 Pólya frequency theorem): strictly positive, even, `C¹`, unit `L¹` integral,
unimodal (`K' ≤ 0` on `[0, ∞)`), vanishing at `+∞`. -/
structure UnitMultipoleKernel (K K' : ℝ → ℝ) : Prop where
  pos : ∀ u, 0 < K u
  even : ∀ u, K (-u) = K u
  hasDeriv : ∀ u, HasDerivAt K (K' u) u
  contDeriv : Continuous K'
  integrable : Integrable K volume
  integrableDeriv : Integrable K' volume
  integral_eq_one : ∫ u, K u = 1
  deriv_nonpos_nonneg : ∀ u, 0 ≤ u → K' u ≤ 0
  tendsto_zero : Tendsto K atTop (𝓝 0)

/-- The cylindrical harmonic Parseval multiplier `F_m(x)` for transverse multipole order `m ≥ 2`
(Lemma 2.1, Step 6): given `I_m(x)` and `I'_m(x)`,
`F_m(x) = (1/2) * [((2^m (m-1)! / x^{m-1}) I'_m(x))^2 + ((2^m m! / x^m) I_m(x))^2
  + ((2^m (m-1)! / x^{m-1}) I_m(x))^2]`. -/
noncomputable def besselFm (m : ℕ) (x Im Im' : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (((2 ^ m * (Nat.factorial (m - 1) : ℝ) / x ^ (m - 1)) * Im') ^ 2 +
     ((2 ^ m * (Nat.factorial m : ℝ) / x ^ m) * Im) ^ 2 +
     ((2 ^ m * (Nat.factorial (m - 1) : ℝ) / x ^ (m - 1)) * Im) ^ 2)

/-! ## Law 1: Round Magnetic Lenses (§3) -/

/-- Round magnetic lens chromatic aberration integral `C_c = ∫_{z_o}^{z_i} κ² h² dz`
(Eq. `eq:Cc_round`). -/
noncomputable def CcRound (κ h : ℝ → ℝ) (z_o z_i : ℝ) : ℝ :=
  ∫ z in z_o..z_i, (κ z) ^ 2 * (h z) ^ 2

/-- Round magnetic lens fourth-order Routhian spherical aberration integral
`C_s = ∫_{z_o}^{z_i} [(1/2)(h')⁴ + κ² h² (h')² + (1/2) κ⁴ h⁴ - (1/2) κ κ'' h⁴] dz`
(Theorem 3.1, Step 1). -/
noncomputable def CsRound (κ κ'' h h' : ℝ → ℝ) (z_o z_i : ℝ) : ℝ :=
  ∫ z in z_o..z_i,
    (1 / 2 : ℝ) * (h' z) ^ 4 + (κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2 +
    (1 / 2 : ℝ) * (κ z) ^ 4 * (h z) ^ 4 - (1 / 2 : ℝ) * (κ z) * (κ'' z) * (h z) ^ 4

/-- One-parameter Scherzer integrand for `C_s` (Eq. `eq:Cs_family`). -/
noncomputable def CsFamilyIntegrand (b : ℝ) (κ κ' h h' : ℝ → ℝ) (z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (κ' z * h z + (2 - 2 * b) * κ z * h' z) ^ 2 * (h z) ^ 2 +
  (1 / 2 + b - 2 * b ^ 2) * (κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2 +
  (1 / 2 + b) * (κ z) ^ 4 * (h z) ^ 4

/-- Exact interior maximizer `b*` of the coupled `(C_s, C_c)` envelope (Theorem 3.1(iii)). -/
noncomputable def bStar (M_inv kmax Cc : ℝ) : ℝ :=
  1 / 4 + 4 * (1 + M_inv ^ 3) ^ 2 / (9 * Real.pi * (1 + M_inv ^ 4) * kmax * Cc)

/-- Continuous bipolar clear-bore comparison envelope `κ̄_{Λ,η}(z)` (Theorem 3.1(iv)). -/
noncomputable def rampEnvelope (kmax η cg R z_o z : ℝ) : ℝ :=
  min kmax (η * kmax + (cg * kmax / R) * (z - z_o))

/-- Continuous unipolar Harnack-gradient comparison envelope `κ̄^+_{Λ,η}(z)` (Theorem 3.1(iv)). -/
noncomputable def unipolarEnvelope (kmax η cgPlus j01 R z_o z : ℝ) : ℝ :=
  min kmax (min (η * kmax * Real.exp (j01 * (z - z_o) / R))
                (η * kmax + (cgPlus * kmax / R) * (z - z_o)))

/-- Monotone-immersed unipolar collimation angle `θ_c = arctan(2 j_{0,1} / Λ)` (Eq. `eq:imm_Cs`). -/
noncomputable def thetaC (Λ j01 : ℝ) : ℝ := Real.arctan (2 * j01 / Λ)

/-- Closed-form monotone-immersed unipolar chromatic excess `Φ_imm(Λ)` (Eq. `eq:imm_excess`). -/
noncomputable def phiImm (Λ j01 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * thetaC Λ j01 + Λ / (4 * j01)

/-- Closed-form monotone-immersed unipolar spherical prefactor (Eq. `eq:imm_Cs`). -/
noncomputable def phiCsImm (Λ j01 : ℝ) : ℝ :=
  (5 / 24 : ℝ) * ((∫ θ in (0 : ℝ)..(thetaC Λ j01), (Real.cos θ) ^ 4) +
    Λ / (8 * j01) * (Real.cos (thetaC Λ j01)) ^ 4)

/-! ## Law 1E: Relativistic Electrostatic Round Lenses (§3) -/

/-- Exact relativistic electrostatic chromatic integrand (Eq. `eq:Cc_elec_exact`), written without
fractional `rpow` using `√(U*)` so algebra is exact for `U* > 0`. -/
noncomputable def CcElecIntegrand (eps : ℝ) (U U' h h' : ℝ → ℝ) (z : ℝ) : ℝ :=
  let u := relPotential eps (U z)
  let g := lorentzFactor eps (U z)
  g / (2 * Real.sqrt u) * (h' z) ^ 2 -
    U' z / (4 * (Real.sqrt u * u)) * h z * h' z +
    3 * g * (U' z) ^ 2 / (16 * (Real.sqrt u * u ^ 2)) * (h z) ^ 2

/-- Relativistic electrostatic chromatic aberration integral `C_c^{elec}` (Eq. `eq:Cc_elec_exact`). -/
noncomputable def CcElec (eps U_o : ℝ) (U U' h h' : ℝ → ℝ) (z_o z_i : ℝ) : ℝ :=
  Real.sqrt (relPotential eps U_o) / lorentzFactor eps U_o *
    ∫ z in z_o..z_i, CcElecIntegrand eps U U' h h' z

/-! ## Law 2: 3D Static Magnetic Multipole Chromatic Matrix (§4) -/

/-- Standard `2 × 2` symplectic matrix `J = !![0, -1; 1, 0]` (Eq. `eq:lab_ode`). -/
def JMat : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- Symmetric traceless quadrupole matrix `G = !![g₁, -g₂; -g₂, -g₁]` (Theorem 4.1). -/
def quadMat (g1 g2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![g1, -g2; -g2, -g1]

/-- Larmor rotation matrix `R(θ) = exp(-θ J) = !![cos θ, sin θ; -sin θ, cos θ]`. -/
noncomputable def rotMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]

/-- Entrywise interval integral of a `2 × 2` real matrix function. -/
noncomputable def matIntegral (F : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => ∫ z in a..b, F z i j

/-- Loewner positive-semidefinite matrix order `A ⪰ B` (`A - B` is positive semidefinite). -/
def LoewnerGE (A B : Matrix (Fin 2) (Fin 2) ℝ) : Prop := (A - B).PosSemidef

/-- Laboratory-frame magnetic multipole chromatic aberration matrix
`C_c = (1/2) ∫_{z_o}^{z_i} (X'_lab)^T X'_lab dz` (Eq. `eq:Cc_mat_id`). -/
noncomputable def CcMagMatrix (X' : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (z_o z_i : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • matIntegral (fun z => (X' z)ᵀ * X' z) z_o z_i

/-! ## Law 3: Crossed-Field (E × B) Achromat Breakdown and Stored Energy (§5) -/

/-- Relativistic crossed-field chromatic aberration matrix (Eq. `eq:Cc_ExB`). -/
noncomputable def CcExBMatrix (q γ0 p0 v0 : ℝ) (D_E X X' : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (z_o z_i : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • matIntegral (fun z => (X' z)ᵀ * X' z) z_o z_i +
  (1 / (2 * γ0 ^ 2 * p0 * v0)) • matIntegral (fun z => (X z)ᵀ * (q • D_E z) * X z) z_o z_i

/-- Sharp 1D `H₀¹([0, L]) ↪ L⁴([0, L])` Sobolev constant `C_{Sob,4} = 3 / (64 𝒦₀⁴)`
(Theorem 5.1(iv)). -/
noncomputable def CSob4 (K0 : ℝ) : ℝ := 3 / (64 * K0 ^ 4)

/-- Realized peak-field resource ratio for the single-mode Kel'man-Yavor column
(Eq. `eq:achromat_ratio`). -/
noncomputable def achromatResourceRatio (lamHat I2' xc : ℝ) : ℝ :=
  (lamHat / Real.pi ^ 2) * (4 * I2' / xc)

/-! ## Law 4: 3D Multipole C_s-Corrector Cost Laws (§6) -/

/-- Local fourth-order octupole contribution to isotropic spherical aberration
`ΔC_s^{oct} = -(6 q / p₀) ∫_{I_c} Im(o(z) u_+(z)² u_-(z)²) dz` (Eq. `eq:oct_Cs`). -/
noncomputable def deltaCsOct (q p0 : ℝ) (o u_p u_m : ℝ → ℂ) (a b : ℝ) : ℝ :=
  -(6 * q / p0) * ∫ z in a..b, (o z * (u_p z) ^ 2 * (u_m z) ^ 2).im

/-- Fourth-order corrected wave aberration `ΔW₄ = (1/4) |ΔC_s| α_max⁴` (Eq. `eq:flux_quantum`). -/
noncomputable def deltaW4 (deltaCs αmax : ℝ) : ℝ := (1 / 4 : ℝ) * |deltaCs| * αmax ^ 4

/-- Symmetric `|z - s|` Hermitian quadratic form of the idealized 4f double-hexapole corrector
`Q[k₃] = ∫_0^{L_h} ∫_0^{L_h} |z - s| k₃(z) conj(k₃(s)) ds dz` (Theorem 6.1, Step 3). -/
noncomputable def hexQuadForm (k3 : ℝ → ℂ) (Lh : ℝ) : ℂ :=
  ∫ z in (0 : ℝ)..Lh, ∫ s in (0 : ℝ)..Lh, ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s)

/-- Double-hexapole third-order spherical aberration contribution `ΔC_s^{hex} = -2 h₀⁴ Re Q[k₃]`. -/
noncomputable def deltaCsHex (h0 : ℝ) (k3 : ℝ → ℂ) (Lh : ℝ) : ℝ :=
  -2 * h0 ^ 4 * (hexQuadForm k3 Lh).re

/-- Nominal octupole-vs-hexapole relativistic crossover rigidity
`Bρ_* = (16/9) B_sat L_h³ / (R_c L_c)` (Theorem 6.1(ii)). -/
noncomputable def crossoverRigidity (Bsat Lh Rc Lc : ℝ) : ℝ :=
  (16 / 9 : ℝ) * Bsat * Lh ^ 3 / (Rc * Lc)

/-! ## Law 5: Wave-Optical Resolution-Aberration-Coherence Law (§7) -/

/-- Exact wave-optical RMS squared probe radius functional (Eq. `eq:probe_var`). -/
noncomputable def probeVarFunctional (k0 Cc σδ gradNormSq intSph intQ2 : ℝ) : ℝ :=
  (1 / k0 ^ 2) * gradNormSq + intSph + Cc ^ 2 * σδ ^ 2 * intQ2

/-- Universal spherical-diffraction constant `c_Sch = √Λ_probe / (2 π)^{3/4}` (Eq. `eq:sph_floor`). -/
noncomputable def cSch (Λ_probe : ℝ) : ℝ :=
  Real.sqrt Λ_probe / (2 * Real.pi) ^ (3 / 4 : ℝ)

/-- Inner-region IMS lower bound `2 (1 - c_b²) α - π² / (4 (c_b - c_a)² α)` for `μ = -α ≤ -7`
(Theorem 7.1, Step 2). -/
noncomputable def imsInnerBound (α ca cb : ℝ) : ℝ :=
  2 * (1 - cb ^ 2) * α - Real.pi ^ 2 / (4 * (cb - ca) ^ 2 * α)

/-- Outer-region IMS lower bound `c_a (c_a + 1) α - 1 / (4 c_a² α) - π² / (4 (c_b - c_a)² α)`
for `μ = -α ≤ -7` (Theorem 7.1, Step 2). -/
noncomputable def imsOuterBound (α ca cb : ℝ) : ℝ :=
  ca * (ca + 1) * α - 1 / (4 * ca ^ 2 * α) - Real.pi ^ 2 / (4 * (cb - ca) ^ 2 * α)

end ChargedParticleOptics
