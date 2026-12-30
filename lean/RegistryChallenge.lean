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
# Registry Challenge: Definitions and 27 Headline Theorems for the Five Laws of Charged-Particle Optics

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

open scoped BigOperators

/-! ## Lemma 2.1 (Section 2): 3D Harmonic Cylindrical Multipole Kernel and Bore-Energy Theorem -/

/-- Lemma 2.1(ii): pointwise solenoid amplitude and bipolar axial-gradient ceilings, given `UnitMultipoleKernel K K'`, `0 < R`, `0 ≤ Bsat`, `AEStronglyMeasurable b0 volume`, and `∀ s, |b0 s| ≤ Bsat`. -/
theorem lemma0_solenoid_bipolar_bounds
    {K K' b0 : ℝ → ℝ} (hK : UnitMultipoleKernel K K')
    {R Bsat : ℝ} (hR : 0 < R) (hBsat : 0 ≤ Bsat)
    (hb0_meas : AEStronglyMeasurable b0 volume)
    (hb0_bound : ∀ s, |b0 s| ≤ Bsat) (z : ℝ) :
    |realConv (rescaledKernel K R) b0 z| ≤ Bsat ∧
    |realConv (rescaledKernelDeriv K' R) b0 z| ≤ (2 * K 0 / R) * Bsat := by sorry

/-- Lemma 2.1(ii): unipolar solenoid axial-gradient ceiling `|realConv (rescaledKernelDeriv K' R) b0 z| ≤ (K 0 / R) * Bsat`, given `UnitMultipoleKernel K K'`, `0 < R`, `0 ≤ Bsat`, `AEStronglyMeasurable b0 volume`, `∀ s, 0 ≤ b0 s`, and `∀ s, b0 s ≤ Bsat` (sharpness not stated). -/
theorem lemma0_solenoid_unipolar_gradient_bound
    {K K' b0 : ℝ → ℝ} (hK : UnitMultipoleKernel K K')
    {R Bsat : ℝ} (hR : 0 < R) (hBsat : 0 ≤ Bsat)
    (hb0_meas : AEStronglyMeasurable b0 volume)
    (hb0_nonneg : ∀ s, 0 ≤ b0 s) (hb0_le : ∀ s, b0 s ≤ Bsat) (z : ℝ) :
    |realConv (rescaledKernelDeriv K' R) b0 z| ≤ (K 0 / R) * Bsat := by sorry

/-- Lemma 2.1(ii): complex multipole (`1 ≤ m`) pointwise amplitude and axial-gradient ceilings, given `UnitMultipoleKernel K K'`, `1 ≤ m`, `0 < R`, `0 ≤ Bsat`, `AEStronglyMeasurable bm volume`, and `∀ s, ‖bm s‖ ≤ Bsat`. -/
theorem lemma0_multipole_bounds
    {K K' : ℝ → ℝ} {bm : ℝ → ℂ} (hK : UnitMultipoleKernel K K')
    (m : ℕ) (hm : 1 ≤ m) {R Bsat : ℝ} (hR : 0 < R) (hBsat : 0 ≤ Bsat)
    (hbm_meas : AEStronglyMeasurable bm volume)
    (hbm_bound : ∀ s, ‖bm s‖ ≤ Bsat) (z : ℝ) :
    ‖((R ^ (m - 1))⁻¹ : ℂ) * complexConv (rescaledKernel K R) bm z‖ ≤ Bsat / R ^ (m - 1) ∧
    ‖((R ^ (m - 1))⁻¹ : ℂ) * complexConv (rescaledKernelDeriv K' R) bm z‖ ≤
      (2 * K 0 / R ^ m) * Bsat := by sorry

/-- Lemma 2.1(iii): single-polarity Harnack log-derivative ceiling `|B' / B| ≤ j1 / R`, given `UnitMultipoleKernel K K'`, `0 < j1`, `0 < R`, `0 ≤ Bsat`, kernel bound `∀ u, |K' u| ≤ j1 * K u`, `AEStronglyMeasurable b0 volume`, `∀ s, 0 ≤ b0 s`, `∀ s, b0 s ≤ Bsat`, and a point `s0` with `ContinuousAt b0 s0` and `0 < b0 s0`. -/
theorem lemma0_harnack_bound
    {K K' b0 : ℝ → ℝ} (hK : UnitMultipoleKernel K K')
    {j1 R Bsat : ℝ} (hj1 : 0 < j1) (hR : 0 < R) (hBsat : 0 ≤ Bsat)
    (hKerHarnack : ∀ u, |K' u| ≤ j1 * K u)
    (hb0_meas : AEStronglyMeasurable b0 volume)
    (hb0_nonneg : ∀ s, 0 ≤ b0 s) (hb0_le : ∀ s, b0 s ≤ Bsat)
    {s0 : ℝ} (hb0_cont : ContinuousAt b0 s0) (hb0_pos : 0 < b0 s0) (z : ℝ) :
    0 < realConv (rescaledKernel K R) b0 z ∧
    |realConv (rescaledKernelDeriv K' R) b0 z / realConv (rescaledKernel K R) b0 z| ≤ j1 / R := by sorry

/-- Lemma 2.1(iv): Parseval wall-energy coercivity and cylindrical bore-energy coercivity across `m = 0` and `2 ≤ m ≤ M`, given `0 < R`, `0 < mu0`, nonnegative integrable densities `BhatSq, k² BhatSq, CmHatSq, k² CmHatSq`, Watson modified-Bessel lower bounds on `I0, I1, Im, Im'` over `r ∈ [0, R]`, integrability hypotheses `hWall_int, hBore_r0_int, hBore_rm_int, hBore_k0_int, hBore_km_int`, and Plancherel wall/bore energy inequalities `hWall_plancherel, hBore_plancherel`. -/
theorem lemma0_parseval_and_bore_energy
    {R mu0 wallEnergy boreEnergy : ℝ} (hR : 0 < R) (hmu0 : 0 < mu0)
    {M : ℕ}
    {BhatSq : ℝ → ℝ} {CmHatSq : ℕ → ℝ → ℝ}
    {I0 I1 : ℝ → ℝ → ℝ} {Im Im' : ℕ → ℝ → ℝ → ℝ}
    (hBhat_nn : ∀ k, 0 ≤ BhatSq k)
    (hCmHat_nn : ∀ m k, 0 ≤ CmHatSq m k)
    (hBhat_int : Integrable BhatSq volume)
    (hBhat_k2_int : Integrable (fun k => k ^ 2 * BhatSq k) volume)
    (hCm_int : ∀ m ∈ Finset.Icc 2 M, Integrable (CmHatSq m) volume)
    (hCm_k2_int : ∀ m ∈ Finset.Icc 2 M, Integrable (fun k => k ^ 2 * CmHatSq m k) volume)
    (hI0 : ∀ k, ∀ r ∈ Icc (0 : ℝ) R, 1 + (|k| * r) ^ 2 / 4 ≤ I0 k r)
    (hI1 : ∀ k, ∀ r ∈ Icc (0 : ℝ) R, |k| * r / 2 ≤ I1 k r)
    (hIm : ∀ m ∈ Finset.Icc 2 M, ∀ k, ∀ r ∈ Ioc (0 : ℝ) R, k ≠ 0 →
      ((|k| * r) ^ m / (2 ^ m * (Nat.factorial m : ℝ))) *
        (1 + (|k| * r) ^ 2 / (4 * ((m : ℝ) + 1))) ≤ Im m k r)
    (hIm' : ∀ m ∈ Finset.Icc 2 M, ∀ k, ∀ r ∈ Ioc (0 : ℝ) R, k ≠ 0 →
      ((|k| * r) ^ (m - 1) / (2 ^ m * (Nat.factorial (m - 1) : ℝ))) *
        (1 + ((m : ℝ) + 2) * (|k| * r) ^ 2 / (4 * (m : ℝ) * ((m : ℝ) + 1))) ≤ Im' m k r)
    (hWall_int : Integrable (fun k =>
      (I0 k R ^ 2 + I1 k R ^ 2) * BhatSq k +
      ∑ m ∈ Finset.Icc 2 M, R ^ (2 * m - 2) * besselFm m (|k| * R) (Im m k R) (Im' m k R) *
        CmHatSq m k) volume)
    (hWall_plancherel : (1 / (2 * Real.pi)) * ∫ k,
      ((I0 k R ^ 2 + I1 k R ^ 2) * BhatSq k +
       ∑ m ∈ Finset.Icc 2 M, R ^ (2 * m - 2) * besselFm m (|k| * R) (Im m k R) (Im' m k R) *
         CmHatSq m k) ≤ wallEnergy)
    (hBore_r0_int : ∀ k, IntervalIntegrable (fun r => 2 * Real.pi * r * (I0 k r ^ 2 + I1 k r ^ 2)) volume 0 R)
    (hBore_rm_int : ∀ m ∈ Finset.Icc 2 M, ∀ k,
      IntervalIntegrable (fun r => 2 * Real.pi * r * r ^ (2 * m - 2) *
        besselFm m (|k| * r) (Im m k r) (Im' m k r)) volume 0 R)
    (hBore_k0_int : Integrable (fun k =>
      (∫ r in (0 : ℝ)..R, 2 * Real.pi * r * (I0 k r ^ 2 + I1 k r ^ 2)) * BhatSq k) volume)
    (hBore_km_int : ∀ m ∈ Finset.Icc 2 M, Integrable (fun k =>
      (∫ r in (0 : ℝ)..R, 2 * Real.pi * r * r ^ (2 * m - 2) *
        besselFm m (|k| * r) (Im m k r) (Im' m k r)) * CmHatSq m k) volume)
    (hBore_plancherel : (1 / (2 * mu0)) * (1 / (2 * Real.pi)) *
      ((∫ k, (∫ r in (0 : ℝ)..R, 2 * Real.pi * r * (I0 k r ^ 2 + I1 k r ^ 2)) * BhatSq k) +
       ∑ m ∈ Finset.Icc 2 M,
         ∫ k, (∫ r in (0 : ℝ)..R, 2 * Real.pi * r * r ^ (2 * m - 2) *
           besselFm m (|k| * r) (Im m k r) (Im' m k r)) * CmHatSq m k) ≤
      boreEnergy) :
    let intB2 := (1 / (2 * Real.pi)) * ∫ k, BhatSq k
    let intB'2 := (1 / (2 * Real.pi)) * ∫ k, k ^ 2 * BhatSq k
    let intCm2 := fun m => (1 / (2 * Real.pi)) * ∫ k, CmHatSq m k
    let intCm'2 := fun m => (1 / (2 * Real.pi)) * ∫ k, k ^ 2 * CmHatSq m k
    (intB2 + (3 / 4 : ℝ) * R ^ 2 * intB'2 +
      ∑ m ∈ Finset.Icc 2 M,
        (R ^ (2 * m - 2) * intCm2 m +
          ((m : ℝ) + 1) / (2 * (m : ℝ) ^ 2) * R ^ (2 * m) * intCm'2 m) ≤ wallEnergy) ∧
    (Real.pi * R ^ 2 / (2 * mu0) * (intB2 + (3 / 8 : ℝ) * R ^ 2 * intB'2) +
      Real.pi * R ^ 2 / (2 * mu0) *
        ∑ m ∈ Finset.Icc 2 M, (R ^ (2 * m - 2) / (m : ℝ)) * intCm2 m ≤ boreEnergy) := by sorry

/-! ## Theorem 3.1 (Section 3): 3D Clear-Bore Quantitative Scherzer and Coupled Aberration Laws -/

/-- Theorem 3.1(iii) (finite real imaging, immersed-inclusive): universal `C_c` and `C_s` floors, one-parameter Pareto family, upper bounds on `b*`, three-term Pareto envelope, and product floor, given `z_o < z_i`, `0 < kmax`, `C²` `κ` (`|κ| ≤ kmax`), and paraxial ray `h'' + κ² h = 0` with `h z_o = 0`, `h' z_o = 1`, `h z_i = 0`, `h' z_i ≠ 0`. -/
theorem law1_universal_floors_finite_image
    {z_o z_i kmax : ℝ} (hzi : z_o < z_i) (hkmax : 0 < kmax)
    {κ κ' κ'' h h' h'' : ℝ → ℝ}
    (hh : ∀ z ∈ Icc z_o z_i, HasDerivAt h (h' z) z)
    (hh' : ∀ z ∈ Icc z_o z_i, HasDerivAt h' (h'' z) z)
    (hκ : ∀ z ∈ Icc z_o z_i, HasDerivAt κ (κ' z) z)
    (hκ' : ∀ z ∈ Icc z_o z_i, HasDerivAt κ' (κ'' z) z)
    (hode : ∀ z ∈ Icc z_o z_i, h'' z + (κ z) ^ 2 * h z = 0)
    (hκ'_cont : ContinuousOn κ' (Icc z_o z_i))
    (hκ''_cont : ContinuousOn κ'' (Icc z_o z_i))
    (hh'_cont : ContinuousOn h' (Icc z_o z_i))
    (hbound : ∀ z ∈ Icc z_o z_i, |κ z| ≤ kmax)
    (hzo : h z_o = 0) (h'zo : h' z_o = 1)
    (hzi0 : h z_i = 0) (h'zi_ne : h' z_i ≠ 0) :
    let M_inv := |h' z_i|
    let Cc := CcRound κ h z_o z_i
    let Cs := CsRound κ κ'' h h' z_o z_i
    (Real.pi / (4 * kmax) * (1 + M_inv ^ 2) ≤ Cc) ∧
    (5 * Real.pi / (128 * kmax) * (1 + M_inv ^ 4) ≤ Cs) ∧
    (∀ b : ℝ, (1 - Real.sqrt 5) / 4 ≤ b → b ≤ (1 + Real.sqrt 5) / 4 →
      (1 / 2 + b - 2 * b ^ 2) * (Real.pi / (16 * kmax)) * (1 + M_inv ^ 4) +
      (1 / 2 + b) * (1 / (9 * kmax ^ 2 * Cc)) * (1 + M_inv ^ 3) ^ 2 ≤ Cs) ∧
    (bStar M_inv kmax Cc ≤ 1 / 4 + 16 / (9 * Real.pi ^ 2) ∧
      bStar M_inv kmax Cc < (1 + Real.sqrt 5) / 4) ∧
    (5 * Real.pi / (128 * kmax) * (1 + M_inv ^ 4) +
      (1 + M_inv ^ 3) ^ 2 / (12 * kmax ^ 2 * Cc) +
      2 * (1 + M_inv ^ 3) ^ 4 / (81 * Real.pi * (1 + M_inv ^ 4) * kmax ^ 3 * Cc ^ 2) ≤ Cs) ∧
    ((3 + Real.sqrt 5) / (36 * kmax ^ 2) * (1 + M_inv ^ 3) ^ 2 ≤ Cs * Cc) := by sorry

/-- Theorem 3.1(iii) (collimation limit `|M| = ∞`): universal `C_c`, `C_s`, one-parameter Pareto family, three-term Pareto envelope, and product floor, given `0 < kmax`, `C²` `κ` (`|κ| ≤ kmax`) on `[z_o, ∞)`, paraxial ray `h'' + κ² h = 0` with `h z_o = 0`, `h' z_o = 1`, collimation limits `CcRound → Cc`, `CsRound → Cs`, and boundary decay `h' h → 0`, `κ κ' h⁴ → 0`, `κ² h³ h' → 0`, `h (h')³ → 0`, `h (h')² → 0`. -/
theorem law1_universal_floors_collimation
    {z_o kmax Cc Cs : ℝ} (hkmax : 0 < kmax)
    {κ κ' κ'' h h' h'' : ℝ → ℝ}
    (hh : ∀ z, z_o ≤ z → HasDerivAt h (h' z) z)
    (hh' : ∀ z, z_o ≤ z → HasDerivAt h' (h'' z) z)
    (hκ : ∀ z, z_o ≤ z → HasDerivAt κ (κ' z) z)
    (hκ' : ∀ z, z_o ≤ z → HasDerivAt κ' (κ'' z) z)
    (hode : ∀ z, z_o ≤ z → h'' z + (κ z) ^ 2 * h z = 0)
    (hκ'_cont : ContinuousOn κ' (Ici z_o))
    (hκ''_cont : ContinuousOn κ'' (Ici z_o))
    (hh'_cont : ContinuousOn h' (Ici z_o))
    (hbound : ∀ z, z_o ≤ z → |κ z| ≤ kmax)
    (hzo : h z_o = 0) (h'zo : h' z_o = 1)
    (hCc_tendsto : Tendsto (fun Z => CcRound κ h z_o Z) atTop (𝓝 Cc))
    (hCs_tendsto : Tendsto (fun Z => CsRound κ κ'' h h' z_o Z) atTop (𝓝 Cs))
    (hbd_c : Tendsto (fun Z => h' Z * h Z) atTop (𝓝 0))
    (hbd_s1 : Tendsto (fun Z => κ Z * κ' Z * (h Z) ^ 4) atTop (𝓝 0))
    (hbd_s2 : Tendsto (fun Z => (κ Z) ^ 2 * (h Z) ^ 3 * h' Z) atTop (𝓝 0))
    (hbd_s3 : Tendsto (fun Z => h Z * (h' Z) ^ 3) atTop (𝓝 0))
    (hbd_s4 : Tendsto (fun Z => h Z * (h' Z) ^ 2) atTop (𝓝 0)) :
    (Real.pi / (4 * kmax) ≤ Cc) ∧
    (5 * Real.pi / (128 * kmax) ≤ Cs) ∧
    (∀ b : ℝ, (1 - Real.sqrt 5) / 4 ≤ b → b ≤ (1 + Real.sqrt 5) / 4 →
      (1 / 2 + b - 2 * b ^ 2) * (Real.pi / (16 * kmax)) +
      (1 / 2 + b) * (1 / (9 * kmax ^ 2 * Cc)) ≤ Cs) ∧
    (5 * Real.pi / (128 * kmax) +
      1 / (12 * kmax ^ 2 * Cc) +
      2 / (81 * Real.pi * kmax ^ 3 * Cc ^ 2) ≤ Cs) ∧
    ((3 + Real.sqrt 5) / (36 * kmax ^ 2) ≤ Cs * Cc) := by sorry

/-- Theorem 3.1(iv) (finite real imaging): bipolar ramp envelope domination, Sturm turning-point ordering `zbar ≤ z_i`, strict excesses `π / 4 < Φ_c` and `5 π / 128 < Φ_s`, and `C_c, C_s` floors, given `z_o < zbar`, `z_o < z_i`, `0 < kmax`, `0 ≤ η < 1`, `0 < cg`, `0 < R`, `C²` `κ` with `|κ| ≤ kmax`, `|κ z_o| ≤ η kmax`, `|κ'| ≤ cg kmax / R`, paraxial ray `h` (`h z_o = 0, h' z_o = 1, h z_i = 0`), and ramp comparison ray `hbar` on `[z_o, zbar]` (`hbar z_o = 0, hbar' z_o = 1, hbar > 0, hbar' ≥ 0, hbar' zbar = 0`). -/
theorem law1_clear_bore_excess
    {z_o zbar z_i kmax η cg R : ℝ}
    (hzbar : z_o < zbar) (hzi : z_o < z_i)
    (hkmax : 0 < kmax) (hη0 : 0 ≤ η) (hη1 : η < 1) (hcg : 0 < cg) (hR : 0 < R)
    {κ κ' κ'' h h' h'' hbar hbar' hbar'' : ℝ → ℝ}
    (hh : ∀ z ∈ Icc z_o z_i, HasDerivAt h (h' z) z)
    (hh' : ∀ z ∈ Icc z_o z_i, HasDerivAt h' (h'' z) z)
    (hκ : ∀ z ∈ Icc z_o z_i, HasDerivAt κ (κ' z) z)
    (hκ' : ∀ z ∈ Icc z_o z_i, HasDerivAt κ' (κ'' z) z)
    (hode : ∀ z ∈ Icc z_o z_i, h'' z + (κ z) ^ 2 * h z = 0)
    (hκ'_cont : ContinuousOn κ' (Icc z_o z_i))
    (hκ''_cont : ContinuousOn κ'' (Icc z_o z_i))
    (hh'_cont : ContinuousOn h' (Icc z_o z_i))
    (hκ_max : ∀ z ∈ Icc z_o z_i, |κ z| ≤ kmax)
    (hκ_zo : |κ z_o| ≤ η * kmax)
    (hκ'_max : ∀ z ∈ Icc z_o z_i, |κ' z| ≤ (cg * kmax) / R)
    (hzo : h z_o = 0) (h'zo : h' z_o = 1) (hzi0 : h z_i = 0)
    (hhbar : ∀ z ∈ Icc z_o zbar, HasDerivAt hbar (hbar' z) z)
    (hhbar' : ∀ z ∈ Icc z_o zbar, HasDerivAt hbar' (hbar'' z) z)
    (hode_bar : ∀ z ∈ Icc z_o zbar,
      hbar'' z + (rampEnvelope kmax η cg R z_o z) ^ 2 * hbar z = 0)
    (hhbar'_cont : ContinuousOn hbar' (Icc z_o zbar))
    (hbar_zo : hbar z_o = 0) (hbar'_zo : hbar' z_o = 1)
    (hbar_pos : ∀ z ∈ Ioc z_o zbar, 0 < hbar z)
    (hbar'_nonneg : ∀ z ∈ Icc z_o zbar, 0 ≤ hbar' z)
    (hbar'_end : hbar' zbar = 0) :
    let Φ_c := kmax * ∫ z in z_o..zbar, (hbar' z) ^ 2
    let Φ_s := (5 * kmax / 24) * ∫ z in z_o..zbar, (hbar' z) ^ 4
    (∀ z ∈ Icc z_o z_i, |κ z| ≤ rampEnvelope kmax η cg R z_o z) ∧
    (zbar ≤ z_i) ∧
    (Real.pi / 4 < Φ_c) ∧
    (5 * Real.pi / 128 < Φ_s) ∧
    (Φ_c / kmax ≤ CcRound κ h z_o z_i) ∧
    (Φ_s / kmax ≤ CsRound κ κ'' h h' z_o z_i) := by sorry

/-- Theorem 3.1(iv): change-of-variables large-bore scaling identity at `η = 0`, given `0 < kmax`, `0 < cg`, `0 < R`, `0 < s1`, `cg * s1 ^ 2 ≤ boreRigidity kmax R`, and `ContinuousOn y' (Icc 0 s1)`. -/
theorem law1_large_bore_scaling
    {z_o kmax cg R s1 : ℝ} (hkmax : 0 < kmax) (hcg : 0 < cg) (hR : 0 < R) (hs1 : 0 < s1)
    (_hΛ : cg * s1 ^ 2 ≤ boreRigidity kmax R)
    {y y' : ℝ → ℝ} (_hy'_cont : ContinuousOn y' (Icc 0 s1)) :
    let α := Real.sqrt (cg * kmax / R)
    let zbar := z_o + s1 / α
    let γ_c := ∫ s in (0 : ℝ)..s1, (y' s) ^ 2
    let γ_s := (5 / 24 : ℝ) * ∫ s in (0 : ℝ)..s1, (y' s) ^ 4
    (kmax * ∫ z in z_o..zbar, (y' (α * (z - z_o))) ^ 2 =
      γ_c * Real.sqrt (boreRigidity kmax R / cg)) ∧
    ((5 * kmax / 24) * ∫ z in z_o..zbar, (y' (α * (z - z_o))) ^ 4 =
      γ_s * Real.sqrt (boreRigidity kmax R / cg)) := by sorry

/-- Theorem 3.1(v) (collimation): crossover-independent Harnack--Tretner geometric floor `R / (2 j01) ≤ Cc`, given `0 < j01`, `0 < R`, `C¹` `κ` with `|κ'| ≤ (j01 / R) |κ|` on `[z_o, ∞)`, paraxial ray `h z_o = 0, h' z_o = 1`, and asymptotic limits `(h' Z)² + (κ Z)² (h Z)² → 0` and `CcRound κ h z_o Z → Cc`. -/
theorem law1_harnack_tretner_collimation
    {z_o j01 R Cc : ℝ} (hj01 : 0 < j01) (hR : 0 < R)
    {κ κ' h h' h'' : ℝ → ℝ}
    (hh : ∀ z, z_o ≤ z → HasDerivAt h (h' z) z)
    (hh' : ∀ z, z_o ≤ z → HasDerivAt h' (h'' z) z)
    (hκ : ∀ z, z_o ≤ z → HasDerivAt κ (κ' z) z)
    (hode : ∀ z, z_o ≤ z → h'' z + (κ z) ^ 2 * h z = 0)
    (hκ'_cont : ContinuousOn κ' (Ici z_o))
    (hHarnack : ∀ z, z_o ≤ z → |κ' z| ≤ (j01 / R) * |κ z|)
    (hzo : h z_o = 0) (h'zo : h' z_o = 1)
    (hD_tendsto : Tendsto (fun Z => (h' Z) ^ 2 + (κ Z) ^ 2 * (h Z) ^ 2) atTop (𝓝 0))
    (hCc_tendsto : Tendsto (fun Z => CcRound κ h z_o Z) atTop (𝓝 Cc)) :
    R / (2 * j01) ≤ Cc := by sorry

/-- Theorem 3.1(v) (monotone immersed unipolar collimation): strict excess `π / 4 < phiImm Λ j01` and closed-form floors `phiImm Λ j01 / kmax ≤ Cc` and `phiCsImm Λ j01 / kmax ≤ Cs`, given `0 < kmax`, `0 < j01`, `0 < R`, `C²` positive `κ ≤ kmax` with `|κ'| ≤ (j01 / R) κ`, monotone paraxial ray `h' > 0`, `h' → 0`, collimation limits `CcRound → Cc`, `CsRound → Cs`, and boundary decay `h' h → 0`, `κ κ' h⁴ → 0`, `κ² h³ h' → 0`, `h (h')³ → 0`. -/
theorem law1_immersed_unipolar_monotone
    {z_o kmax j01 R Cc Cs : ℝ} (hkmax : 0 < kmax) (hj01 : 0 < j01) (hR : 0 < R)
    {κ κ' κ'' h h' h'' : ℝ → ℝ}
    (hh : ∀ z, z_o ≤ z → HasDerivAt h (h' z) z)
    (hh' : ∀ z, z_o ≤ z → HasDerivAt h' (h'' z) z)
    (hκ : ∀ z, z_o ≤ z → HasDerivAt κ (κ' z) z)
    (hκ' : ∀ z, z_o ≤ z → HasDerivAt κ' (κ'' z) z)
    (hode : ∀ z, z_o ≤ z → h'' z + (κ z) ^ 2 * h z = 0)
    (hκ_pos : ∀ z, z_o ≤ z → 0 < κ z)
    (hκ_le : ∀ z, z_o ≤ z → κ z ≤ kmax)
    (hκ'_cont : ContinuousOn κ' (Ici z_o))
    (hκ''_cont : ContinuousOn κ'' (Ici z_o))
    (hHarnack : ∀ z, z_o ≤ z → |κ' z| ≤ (j01 / R) * κ z)
    (hzo : h z_o = 0) (h'zo : h' z_o = 1)
    (hh'_pos : ∀ z, z_o ≤ z → 0 < h' z)
    (hh'_tendsto : Tendsto h' atTop (𝓝 0))
    (hCc_tendsto : Tendsto (fun Z => CcRound κ h z_o Z) atTop (𝓝 Cc))
    (hCs_tendsto : Tendsto (fun Z => CsRound κ κ'' h h' z_o Z) atTop (𝓝 Cs))
    (hbd_c : Tendsto (fun Z => h' Z * h Z) atTop (𝓝 0))
    (hbd_s1 : Tendsto (fun Z => κ Z * κ' Z * (h Z) ^ 4) atTop (𝓝 0))
    (hbd_s2 : Tendsto (fun Z => (κ Z) ^ 2 * (h Z) ^ 3 * h' Z) atTop (𝓝 0))
    (hbd_s3 : Tendsto (fun Z => h Z * (h' Z) ^ 3) atTop (𝓝 0)) :
    let Λ := boreRigidity kmax R
    (Real.pi / 4 < phiImm Λ j01) ∧
    (phiImm Λ j01 / kmax ≤ Cc) ∧
    (phiCsImm Λ j01 / kmax ≤ Cs) := by sorry

/-! ## Theorem 3.2 (Section 3): Relativistic Electrostatic Round-Lens Companion -/

/-- Theorem 3.2(ii) (finite real imaging, base `π / 4` factor at both ends): relativistic electrostatic Picht chromatic floor, given `z_o < z_i`, `0 ≤ eps`, `0 < Umin`, `0 < Ebr`, `C²` potential `Umin ≤ U ≤ Umax` with `|U'| ≤ Ebr`, and relativistic electrostatic paraxial ray `h` (`h z_o = 0, h' z_o = 1, h z_i = 0`). -/
theorem law1E_picht_floor_finite_image
    {z_o z_i eps Umin Umax Ebr : ℝ}
    (hzi : z_o < z_i) (heps : 0 ≤ eps) (hUmin : 0 < Umin) (hEbr : 0 < Ebr)
    {U U' U'' h h' h'' : ℝ → ℝ}
    (hU_bounds : ∀ z ∈ Icc z_o z_i, Umin ≤ U z ∧ U z ≤ Umax)
    (hdU : ∀ z ∈ Icc z_o z_i, HasDerivAt U (U' z) z)
    (hdU' : ∀ z ∈ Icc z_o z_i, HasDerivAt U' (U'' z) z)
    (hdh : ∀ z ∈ Icc z_o z_i, HasDerivAt h (h' z) z)
    (hdh' : ∀ z ∈ Icc z_o z_i, HasDerivAt h' (h'' z) z)
    (hU'_cont : ContinuousOn U' (Icc z_o z_i))
    (hU''_cont : ContinuousOn U'' (Icc z_o z_i))
    (hh'_cont : ContinuousOn h' (Icc z_o z_i))
    (hE_wall : ∀ z ∈ Icc z_o z_i, |U' z| ≤ Ebr)
    (hode : ∀ z ∈ Icc z_o z_i,
      h'' z + (lorentzFactor eps (U z) * U' z / (2 * relPotential eps (U z))) * h' z +
      (lorentzFactor eps (U z) * U'' z / (4 * relPotential eps (U z))) * h z = 0)
    (hzo : h z_o = 0) (h'zo : h' z_o = 1) (hzi0 : h z_i = 0) :
    let Uo := U z_o
    let Ui := U z_i
    let M_inv := Real.sqrt (relPotential eps Ui) * |h' z_i| / Real.sqrt (relPotential eps Uo)
    let gmax := lorentzFactor eps Umax
    let kEmax := kappaEMax eps Umin Ebr
    (relPotential eps Uo / lorentzFactor eps Uo) *
      ((6 * gmax ^ 2 - 1) / (2 * gmax * (gmax ^ 2 + 2) * relPotential eps Umax)) *
      (1 / kEmax) *
      (Real.pi / 4 + (Real.pi / 4) * M_inv ^ 2 *
        Real.sqrt (relPotential eps Uo / relPotential eps Ui)) ≤
      CcElec eps Uo U U' h h' z_o z_i := by sorry

/-! ## Theorem 4.1 (Section 4): 3D Static Magnetic Multipole Chromatic Matrix Law -/

/-- Theorem 4.1(i): exact symmetric strictly positive-definite Dirichlet chromatic matrix identity `-(1 / 2) • ((X' z_i)ᵀ * Xdot z_i) = CcMagMatrix X' z_o z_i`, given `z_o < z_i`, `p0 ≠ 0`, `C¹` `B`, symmetric `G`, axial-ray matrix `X` (`X z_o = 0, X' z_o = 1, X z_i = 0`) and `Xdot` (`Xdot z_o = 0`) solving the coupled lab-frame ODEs. -/
theorem law2_dirichlet_matrix_identity
    {z_o z_i p0 q : ℝ} (hzi : z_o < z_i) (hp0 : p0 ≠ 0)
    {B B' : ℝ → ℝ} {G X X' X'' Xdot Xdot' Xdot'' : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB : ∀ z ∈ Icc z_o z_i, HasDerivAt B (B' z) z)
    (hG_symm : ∀ z ∈ Icc z_o z_i, (G z)ᵀ = G z)
    (hX : ∀ z ∈ Icc z_o z_i, ∀ i j, HasDerivAt (fun t => X t i j) (X' z i j) z)
    (hX' : ∀ z ∈ Icc z_o z_i, ∀ i j, HasDerivAt (fun t => X' t i j) (X'' z i j) z)
    (hXd : ∀ z ∈ Icc z_o z_i, ∀ i j, HasDerivAt (fun t => Xdot t i j) (Xdot' z i j) z)
    (hXd' : ∀ z ∈ Icc z_o z_i, ∀ i j, HasDerivAt (fun t => Xdot' t i j) (Xdot'' z i j) z)
    (hX'_cont : ∀ i j, ContinuousOn (fun z => X' z i j) (Icc z_o z_i))
    (_hX''_cont : ∀ i j, ContinuousOn (fun z => X'' z i j) (Icc z_o z_i))
    (hodeX : ∀ z ∈ Icc z_o z_i,
      p0 • X'' z + (q * B z) • (JMat * X' z) + ((1 / 2 : ℝ) * q * B' z) • (JMat * X z) +
      q • (G z * X z) = 0)
    (hodeXd : ∀ z ∈ Icc z_o z_i,
      -(p0 • Xdot'' z + (q * B z) • (JMat * Xdot' z) +
        ((1 / 2 : ℝ) * q * B' z) • (JMat * Xdot z) + q • (G z * Xdot z)) = p0 • X'' z)
    (hXzo : X z_o = 0) (hX'zo : X' z_o = 1) (hXzi : X z_i = 0) (hXdzo : Xdot z_o = 0) :
    let Cc := CcMagMatrix X' z_o z_i
    (-(1 / 2 : ℝ) • ((X' z_i)ᵀ * Xdot z_i) = Cc) ∧
    (Ccᵀ = Cc) ∧
    Cc.PosDef := by sorry

/-- Theorem 4.1(iii): universal 3D bore-saturation Loewner matrix floor `CcMagMatrix ⪰ (π / (8 √Λ_max)) • (1 + (X' z_i)ᵀ * X' z_i)`, given `z_o < z_i`, `0 < p0`, `q ≠ 0`, `0 < kmax`, `0 < R`, `C¹` `B`, continuous `g1, g2`, axial-ray matrix `X` (`X z_o = 0, X' z_o = 1, X z_i = 0`) solving the lab-frame ODE, solenoid bound `|q B / (2 p0)| ≤ kmax`, and quadrupole bound `|q| / p0 * quadrupoleStrength g1 g2 ≤ 2 kmax / R`. -/
theorem law2_universal_loewner_floor
    {z_o z_i p0 q kmax R : ℝ} (hzi : z_o < z_i) (hp0 : 0 < p0) (_hq : q ≠ 0)
    (hkmax : 0 < kmax) (hR : 0 < R)
    {B B' g1 g2 : ℝ → ℝ} {X X' X'' : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (_hB : ∀ z ∈ Icc z_o z_i, HasDerivAt B (B' z) z)
    (_hB_cont : ContinuousOn B (Icc z_o z_i))
    (_hB'_cont : ContinuousOn B' (Icc z_o z_i))
    (_hg1_cont : ContinuousOn g1 (Icc z_o z_i))
    (_hg2_cont : ContinuousOn g2 (Icc z_o z_i))
    (hX : ∀ z ∈ Icc z_o z_i, ∀ i j, HasDerivAt (fun t => X t i j) (X' z i j) z)
    (hX' : ∀ z ∈ Icc z_o z_i, ∀ i j, HasDerivAt (fun t => X' t i j) (X'' z i j) z)
    (hX'_cont : ∀ i j, ContinuousOn (fun z => X' z i j) (Icc z_o z_i))
    (_hX''_cont : ∀ i j, ContinuousOn (fun z => X'' z i j) (Icc z_o z_i))
    (hode : ∀ z ∈ Icc z_o z_i,
      p0 • X'' z + (q * B z) • (JMat * X' z) + ((1 / 2 : ℝ) * q * B' z) • (JMat * X z) +
      q • (quadMat (g1 z) (g2 z) * X z) = 0)
    (hB_bound : ∀ z ∈ Icc z_o z_i, |q * B z / (2 * p0)| ≤ kmax)
    (hg_bound : ∀ z ∈ Icc z_o z_i, |q| / p0 * quadrupoleStrength (g1 z) (g2 z) ≤ 2 * kmax / R)
    (hXzo : X z_o = 0) (hX'zo : X' z_o = 1) (hXzi : X z_i = 0) :
    LoewnerGE (CcMagMatrix X' z_o z_i)
      ((Real.pi / (8 * Real.sqrt (lambdaMax kmax R))) •
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (X' z_i)ᵀ * X' z_i)) := by sorry

/-- Theorem 4.1(ii) (unshielded working-distance floor): Loewner lower bound on disjoint drifts `[z_o, z_o + d_o]` and `[z_i - d_i, z_i]`, given `0 ≤ d_o, d_i`, `d_o + d_i ≤ z_i - z_o`, `0 < p0`, `0 < Λwd`, `√Λwd * d_o ≤ π / 2`, `√Λwd * d_i ≤ π / 2`, axial-ray matrix `X` (`X z_o = 0, X' z_o = 1, X z_i = 0`) solving the lab-frame ODE, and residual field bound `≤ Λwd` on both drifts. -/
theorem law2_unshielded_working_distance
    {z_o z_i d_o d_i p0 q Λwd : ℝ}
    (hdo : 0 ≤ d_o) (hdi : 0 ≤ d_i) (hsum : d_o + d_i ≤ z_i - z_o)
    (hp0 : 0 < p0) (hΛwd : 0 < Λwd)
    (hdo_le : Real.sqrt Λwd * d_o ≤ Real.pi / 2)
    (hdi_le : Real.sqrt Λwd * d_i ≤ Real.pi / 2)
    {B B' g1 g2 : ℝ → ℝ} {X X' X'' : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (_hB : ∀ z ∈ Icc z_o z_i, HasDerivAt B (B' z) z)
    (_hB_cont : ContinuousOn B (Icc z_o z_i))
    (_hB'_cont : ContinuousOn B' (Icc z_o z_i))
    (_hg1_cont : ContinuousOn g1 (Icc z_o z_i))
    (_hg2_cont : ContinuousOn g2 (Icc z_o z_i))
    (hX : ∀ z ∈ Icc z_o z_i, ∀ i j, HasDerivAt (fun t => X t i j) (X' z i j) z)
    (hX' : ∀ z ∈ Icc z_o z_i, ∀ i j, HasDerivAt (fun t => X' t i j) (X'' z i j) z)
    (hX'_cont : ∀ i j, ContinuousOn (fun z => X' z i j) (Icc z_o z_i))
    (_hX''_cont : ∀ i j, ContinuousOn (fun z => X'' z i j) (Icc z_o z_i))
    (hode : ∀ z ∈ Icc z_o z_i,
      p0 • X'' z + (q * B z) • (JMat * X' z) + ((1 / 2 : ℝ) * q * B' z) • (JMat * X z) +
      q • (quadMat (g1 z) (g2 z) * X z) = 0)
    (hwd_left : ∀ z ∈ Icc z_o (z_o + d_o),
      (q * B z / (2 * p0)) ^ 2 + |q| / p0 * quadrupoleStrength (g1 z) (g2 z) ≤ Λwd)
    (hwd_right : ∀ z ∈ Icc (z_i - d_i) z_i,
      (q * B z / (2 * p0)) ^ 2 + |q| / p0 * quadrupoleStrength (g1 z) (g2 z) ≤ Λwd)
    (hXzo : X z_o = 0) (hX'zo : X' z_o = 1) (hXzi : X z_i = 0) :
    LoewnerGE (CcMagMatrix X' z_o z_i)
      ((d_o / 2 * (1 - (1 / 3 : ℝ) * Λwd * d_o ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
       (d_i / 2 * (1 - (1 / 3 : ℝ) * Λwd * d_i ^ 2)) • ((X' z_i)ᵀ * X' z_i)) := by sorry

/-! ## Theorem 5.1 (Section 5): Relativistic Crossed-Field (E x B) Achromat Breakdown and Stored Energy -/

/-- Theorem 5.1(i): exact relativistic crossed-field (`E × B`) chromatic matrix identity `-(p0 * v0 / 2) • ((X' z_i)ᵀ * X_E z_i) = CcExBMatrix`, given `z_o < z_i`, `p0, v0, γ0 ≠ 0`, `C¹` `B`, symmetric `G_B, D_E`, axial-ray matrix `X` (`X z_o = 0, X z_i = 0`), and energy-derivative matrix `X_E` (`X_E z_o = 0`) solving the coupled crossed-field ODEs. -/
theorem law3_chromatic_identity
    {z_o z_i q γ0 p0 v0 : ℝ} (hzi : z_o < z_i) (hγ0 : 0 < γ0) (hp0 : 0 < p0) (hv0 : 0 < v0)
    {B B' : ℝ → ℝ} {G_B D_E X X' X'' Xd Xd' Xd'' : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB : ∀ z ∈ Icc z_o z_i, HasDerivAt B (B' z) z)
    (hGB_symm : ∀ z ∈ Icc z_o z_i, (G_B z)ᵀ = G_B z)
    (hDE_symm : ∀ z ∈ Icc z_o z_i, (D_E z)ᵀ = D_E z)
    (hX : ∀ z ∈ Icc z_o z_i, ∀ i j, HasDerivAt (fun t => X t i j) (X' z i j) z)
    (hX' : ∀ z ∈ Icc z_o z_i, ∀ i j, HasDerivAt (fun t => X' t i j) (X'' z i j) z)
    (hXd : ∀ z ∈ Icc z_o z_i, ∀ i j, HasDerivAt (fun t => Xd t i j) (Xd' z i j) z)
    (hXd' : ∀ z ∈ Icc z_o z_i, ∀ i j, HasDerivAt (fun t => Xd' t i j) (Xd'' z i j) z)
    (hX'_cont : ∀ i j, ContinuousOn (fun z => X' z i j) (Icc z_o z_i))
    (hX''_cont : ∀ i j, ContinuousOn (fun z => X'' z i j) (Icc z_o z_i))
    (hDE_cont : ∀ i j, ContinuousOn (fun z => D_E z i j) (Icc z_o z_i))
    (hodeX : ∀ z ∈ Icc z_o z_i,
      p0 • X'' z + (q * B z) • (JMat * X' z) + ((1 / 2 : ℝ) * q * B' z) • (JMat * X z) +
      (q / v0) • (D_E z * X z) + q • (G_B z * X z) = 0)
    (hodeXd : ∀ z ∈ Icc z_o z_i,
      -(p0 • Xd'' z + (q * B z) • (JMat * Xd' z) + ((1 / 2 : ℝ) * q * B' z) • (JMat * Xd z) +
        (q / v0) • (D_E z * Xd z) + q • (G_B z * Xd z)) =
      (1 / v0) • X'' z - (q / (γ0 ^ 2 * p0 * v0 ^ 2)) • (D_E z * X z))
    (hXzo : X z_o = 0) (hXzi : X z_i = 0) (hXdzo : Xd z_o = 0) :
    -((p0 * v0 / 2) • ((X' z_i)ᵀ * Xd z_i)) = CcExBMatrix q γ0 p0 v0 D_E X X' z_o z_i := by sorry

/-- Theorem 5.1(ii) (pointwise round-beam trace inequality): `-|q| * quadrupoleStrength d1 d2 * (lam1 - lam2) ≤ Matrix.trace (Xᵀ * (q • quadMat d1 d2) * X)`, given `lam2 ≤ lam1`, `lam1 + lam2 = Matrix.trace (X * Xᵀ)`, and `lam1 * lam2 = (X * Xᵀ).det`. -/
theorem law3_round_beam_nogo
    (q d1 d2 lam1 lam2 : ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ)
    (hlam_ge : lam2 ≤ lam1)
    (hsum : lam1 + lam2 = Matrix.trace (X * Xᵀ))
    (hprod : lam1 * lam2 = (X * Xᵀ).det) :
    -|q| * quadrupoleStrength d1 d2 * (lam1 - lam2) ≤
      Matrix.trace (Xᵀ * (q • quadMat d1 d2) * X) := by sorry

/-- Theorem 5.1(ii) (Kel'man--Yavor diagonal achromat construction): given `0 < L`, `γ0, p0, v0, q ≠ 0`, `0 < lam1`, and a positive Dirichlet eigenfunction `u` of `-u'' = lam1 * sin(2 π / L * z) * u` on `[0, L]` with `u 0 = 0`, `u L = 0`, `u > 0` on `(0, L)`, `u' 0 > 0`, `u' L < 0`, the diagonal matrix `X = diag(u / u' 0, u(L - ·) / (-u' L))` satisfies `X 0 = 0`, `X L = 0`, `X' 0 = 1`, `det (X z) > 0` on `(0, L)`, and `CcExBMatrix = 0`. -/
theorem law3_kelman_yavor_achromat
    {L γ0 p0 v0 q lam1 : ℝ} (hL : 0 < L) (hγ0 : 1 < γ0) (hp0 : 0 < p0) (hv0 : 0 < v0)
    (hq : q ≠ 0) (hlam1 : 0 < lam1)
    {u u' u'' : ℝ → ℝ}
    (hu : ∀ z ∈ Icc 0 L, HasDerivAt u (u' z) z)
    (hu' : ∀ z ∈ Icc 0 L, HasDerivAt u' (u'' z) z)
    (hu'_cont : ContinuousOn u' (Icc 0 L))
    (hode : ∀ z ∈ Icc 0 L, -(u'' z) = lam1 * Real.sin (2 * Real.pi / L * z) * u z)
    (hu0 : u 0 = 0) (huL : u L = 0)
    (hu_pos : ∀ z ∈ Ioo 0 L, 0 < u z)
    (hu'0 : 0 < u' 0) (hu'L : u' L < 0) :
    let gE := -(γ0 ^ 2 * p0 * v0 * lam1) / q
    let D_E : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun z => (gE * Real.sin (2 * Real.pi / L * z)) • quadMat 1 0
    let hx := fun z => u z / u' 0
    let hy := fun z => u (L - z) / (-u' L)
    let hx' := fun z => u' z / u' 0
    let hy' := fun z => -u' (L - z) / (-u' L)
    let X : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun z => !![hx z, 0; 0, hy z]
    let X' : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun z => !![hx' z, 0; 0, hy' z]
    X 0 = 0 ∧ X L = 0 ∧ X' 0 = 1 ∧
    (∀ z ∈ Ioo 0 L, 0 < (X z).det) ∧
    CcExBMatrix q γ0 p0 v0 D_E X X' 0 L = 0 := by sorry

/-- Theorem 5.1(iii): relativistic breakdown-length floor `π² * (m * c² / e) * γ0 * (γ0² - 1) ≤ Ebr * (z_i - z_o)² / Rc` (equivalently `π² γ₀² p₀ v₀ / |q| ≤ E_br L² / R_c`), given `z_o < z_i`, `0 < Rc, Ebr, γ0, p0, v0, m, c, e`, `|q| = e`, `p0 * v0 = (γ0² - 1) / γ0 * (m * c²)`, axial-ray matrix `X` (`X z_o = 0, X z_i = 0`), nonzero vector `v` with `0 < ∫ ‖X v‖²`, electric quadrupole bound `quadrupoleStrength (d1 z) (d2 z) ≤ Ebr / Rc`, and `v ⬝ᵥ (CcExBMatrix *ᵥ v) ≤ 0`. -/
theorem law3_breakdown_length_floor
    {z_o z_i e m c γ0 p0 v0 Ebr Rc : ℝ}
    (hzi : z_o < z_i) (he : 0 < e) (hm : 0 < m) (hc : 0 < c)
    (hγ0 : 1 < γ0) (hp0 : 0 < p0) (hv0 : 0 < v0) (hEbr : 0 ≤ Ebr) (hRc : 0 < Rc)
    (hrel : p0 * v0 = (γ0 ^ 2 - 1) / γ0 * (m * c ^ 2))
    {q : ℝ} (hq : |q| = e)
    {d1 d2 : ℝ → ℝ} {X X' : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hX : ∀ z ∈ Icc z_o z_i, ∀ i j, HasDerivAt (fun t => X t i j) (X' z i j) z)
    (hX'_cont : ∀ i j, ContinuousOn (fun z => X' z i j) (Icc z_o z_i))
    (hd1_cont : ContinuousOn d1 (Icc z_o z_i))
    (hd2_cont : ContinuousOn d2 (Icc z_o z_i))
    (hgE_bound : ∀ z ∈ Icc z_o z_i, quadrupoleStrength (d1 z) (d2 z) ≤ Ebr / Rc)
    (hXzo : X z_o = 0) (hX'zo : X' z_o = 1) (hXzi : X z_i = 0)
    {v : Fin 2 → ℝ} (hv_ne : v ≠ 0)
    (hachrom : dotProduct v
      (CcExBMatrix q γ0 p0 v0 (fun z => quadMat (d1 z) (d2 z)) X X' z_o z_i *ᵥ v) ≤ 0) :
    Real.pi ^ 2 * (m * c ^ 2 / e) * γ0 * (γ0 ^ 2 - 1) ≤ Ebr * (z_i - z_o) ^ 2 / Rc := by sorry

/-- Theorem 5.1(iv): finite-energy electric stored-energy lower bound `UE ≥ ...`, given `z_o < z_i`, `0 < Rc, eps0, γ0, p0, v0, m, c, e, K0`, `|q| = e`, `p0 * v0 = (γ0² - 1) / γ0 * (m * c²)`, axial-ray matrix `X` (`X z_o = 0, X z_i = 0`), nonzero `v` with `0 < ∫ ‖X v‖²`, the 1D `H₀¹ ↪ L⁴` Sobolev inequality `hSob` with constant `CSob4 K0`, bore-energy coercivity `hUE_bore`, and `v ⬝ᵥ (CcExBMatrix *ᵥ v) ≤ 0`. -/
theorem law3_stored_energy_floor
    {z_o z_i e m c γ0 p0 v0 eps0 Rc UE K0 : ℝ}
    (hzi : z_o < z_i) (he : 0 < e) (hm : 0 < m) (hc : 0 < c)
    (hγ0 : 1 < γ0) (hp0 : 0 < p0) (hv0 : 0 < v0)
    (heps0 : 0 < eps0) (hRc : 0 < Rc) (hK0 : 0 < K0)
    (hrel : p0 * v0 = (γ0 ^ 2 - 1) / γ0 * (m * c ^ 2))
    {q : ℝ} (hq : |q| = e)
    {d1 d2 : ℝ → ℝ} {X X' : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hX : ∀ z ∈ Icc z_o z_i, ∀ i j, HasDerivAt (fun t => X t i j) (X' z i j) z)
    (hX'_cont : ∀ i j, ContinuousOn (fun z => X' z i j) (Icc z_o z_i))
    (hd1_cont : ContinuousOn d1 (Icc z_o z_i))
    (hd2_cont : ContinuousOn d2 (Icc z_o z_i))
    (hXzo : X z_o = 0) (hX'zo : X' z_o = 1) (hXzi : X z_i = 0)
    {v : Fin 2 → ℝ} (hv_ne : v ≠ 0)
    (hachrom : dotProduct v
      (CcExBMatrix q γ0 p0 v0 (fun z => quadMat (d1 z) (d2 z)) X X' z_o z_i *ᵥ v) ≤ 0)
    (hSob : ∫ z in z_o..z_i, (dotProduct (X z *ᵥ v) (X z *ᵥ v)) ^ 2 ≤
      CSob4 K0 * (z_i - z_o) ^ 3 * (∫ z in z_o..z_i, dotProduct (X' z *ᵥ v) (X' z *ᵥ v)) ^ 2)
    (hUE_bore : Real.pi * eps0 * Rc ^ 4 / 4 *
      (∫ z in z_o..z_i, (quadrupoleStrength (d1 z) (d2 z)) ^ 2) ≤ UE) :
    Real.pi * eps0 * Rc ^ 4 / (4 * CSob4 K0 * (z_i - z_o) ^ 3) *
      (m * c ^ 2 / e) ^ 2 * γ0 ^ 2 * (γ0 ^ 2 - 1) ^ 2 ≤ UE := by sorry

/-! ## Theorem 6.1 (Section 6): 3D Multipole C_s-Corrector Cost Laws and Relativistic Crossover -/

/-- Theorem 6.1(i)(a): octupole flux-quantum wave-aberration ceiling `|ΔW_4| / lamdB ≤ (3 / 64) * (Bsat * Rc * (b - a)) / fluxQuantum hPlanck e`, given `a ≤ b`, `0 < e, p0, Bsat, Rc, hPlanck, αmax`, `|q| = e`, `lamdB = hPlanck / p0`, integrable integrand `hint`, clear-bore octupole bound `‖o z‖ ≤ Bsat / Rc ^ 3`, and beam-clearance bound `(‖u_p z‖ + ‖u_m z‖) * αmax ≤ Rc`. -/
theorem law4_octupole_flux_quantum_ceiling
    {a b q e p0 Bsat Rc αmax h lamdB : ℝ}
    (hab : a ≤ b) (he : 0 < e) (hq : |q| = e) (hp0 : 0 < p0)
    (hBsat : 0 ≤ Bsat) (hRc : 0 < Rc) (hα : 0 < αmax)
    (hh : 0 < h) (hlam : 0 < lamdB) (hdeBroglie : p0 * lamdB = h)
    {o u_p u_m : ℝ → ℂ}
    (hint : IntervalIntegrable (fun z => (o z * (u_p z) ^ 2 * (u_m z) ^ 2).im) volume a b)
    (ho_bound : ∀ z ∈ Icc a b, ‖o z‖ ≤ Bsat / Rc ^ 3)
    (hclear : ∀ z ∈ Icc a b, ∀ φ : ℝ,
      ‖(αmax : ℂ) * (u_p z * Complex.exp (Complex.I * φ) +
        u_m z * Complex.exp (-(Complex.I * φ)))‖ ≤ Rc) :
    let Lc := b - a
    let dCs := deltaCsOct q p0 o u_p u_m a b
    (|dCs| * αmax ^ 4 ≤ (3 / 8 : ℝ) * (e * Bsat * Rc * Lc / p0)) ∧
    (deltaW4 dCs αmax / lamdB ≤ (3 / 64 : ℝ) * (Bsat * Rc * Lc / fluxQuantum h e)) := by sorry

/-- Theorem 6.1(i)(b): global chromatic-octupole Sobolev and `L^∞` penalty bounding `|deltaCsOct|` by `(tr C_c)²` for complex normal modes `u_p, u_m` defined directly from `X`, given `z_o ≤ a ≤ b ≤ z_i`, `z_o < z_i`, `0 < e, p0, Rc, K0`, `|q| = e`, `0 ≤ Bsat`, `C¹` `X` with `X z_o = 0, X z_i = 0`, `‖o z‖ ≤ Bsat / Rc ^ 3`, integrable integrand `hint`, and the matrix Frobenius Sobolev inequality `hSob`. -/
theorem law4_octupole_chromatic_penalty
    {z_o a b z_i q e p0 Bsat Rc K0 : ℝ}
    (hza : z_o ≤ a) (hab : a ≤ b) (hbz : b ≤ z_i) (hzi : z_o < z_i)
    (he : 0 < e) (hq : |q| = e) (hp0 : 0 < p0)
    (hBsat : 0 ≤ Bsat) (hRc : 0 < Rc) (_hK0 : 0 < K0)
    {o : ℝ → ℂ} {X X' : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hX : ∀ z ∈ Icc z_o z_i, ∀ i j, HasDerivAt (fun t => X t i j) (X' z i j) z)
    (hX'_cont : ∀ i j, ContinuousOn (fun z => X' z i j) (Icc z_o z_i))
    (hXzo : X z_o = 0) (hXzi : X z_i = 0)
    (ho_bound : ∀ z ∈ Icc a b, ‖o z‖ ≤ Bsat / Rc ^ 3)
    (hint : IntervalIntegrable (fun z =>
      (o z *
        ((((X z 0 0 + X z 1 1 : ℝ) : ℂ) + Complex.I * ((X z 1 0 - X z 0 1 : ℝ) : ℂ)) / 2) ^ 2 *
        ((((X z 0 0 - X z 1 1 : ℝ) : ℂ) + Complex.I * ((X z 1 0 + X z 0 1 : ℝ) : ℂ)) / 2) ^ 2).im)
      volume a b)
    (hSob : ∫ z in z_o..z_i, (Matrix.trace ((X z)ᵀ * X z)) ^ 2 ≤
      CSob4 K0 * (z_i - z_o) ^ 3 * (∫ z in z_o..z_i, Matrix.trace ((X' z)ᵀ * X' z)) ^ 2) :
    let u_p : ℝ → ℂ := fun z =>
      (((X z 0 0 + X z 1 1 : ℝ) : ℂ) + Complex.I * ((X z 1 0 - X z 0 1 : ℝ) : ℂ)) / 2
    let u_m : ℝ → ℂ := fun z =>
      (((X z 0 0 - X z 1 1 : ℝ) : ℂ) + Complex.I * ((X z 1 0 + X z 0 1 : ℝ) : ℂ)) / 2
    let L := z_i - z_o
    let Lc := b - a
    let trCc := Matrix.trace (CcMagMatrix X' z_o z_i)
    |deltaCsOct q p0 o u_p u_m a b| ≤
      min ((3 * CSob4 K0 / 2) * L ^ 3) ((3 / 32 : ℝ) * Lc * L ^ 2) *
        (e * Bsat / (p0 * Rc ^ 3)) * trCc ^ 2 := by sorry

/-- Theorem 6.1(ii): double-hexapole rigidity-squared and bore-radius-independent ceilings for `|deltaCsHex h0 k3 Lh|`, given `0 ≤ Lh, Bsat, h0, αmax`, `0 < e, p0, Rc`, `h0 * αmax ≤ Rc`, `ContinuousOn k3 (Icc 0 Lh)`, and `‖k3 z‖ ≤ e * Bsat / (p0 * Rc ^ 2)`. -/
theorem law4_hexapole_ceiling
    {Lh e Bsat p0 Rc h0 αmax : ℝ}
    (hLh : 0 ≤ Lh) (he : 0 < e) (hBsat : 0 ≤ Bsat) (hp0 : 0 < p0)
    (hRc : 0 < Rc) (hh0 : 0 ≤ h0) (hα : 0 ≤ αmax) (hclear : h0 * αmax ≤ Rc)
    {k3 : ℝ → ℂ} (hk3_cont : ContinuousOn k3 (Icc 0 Lh))
    (hk3_bound : ∀ z ∈ Icc 0 Lh, ‖k3 z‖ ≤ e * Bsat / (p0 * Rc ^ 2)) :
    (|deltaCsHex h0 k3 Lh| ≤ (2 / 3 : ℝ) * (e * Bsat / (p0 * Rc ^ 2)) ^ 2 * Lh ^ 3 * h0 ^ 4) ∧
    (|deltaCsHex h0 k3 Lh| * αmax ^ 4 ≤ (2 / 3 : ℝ) * (e * Bsat / p0) ^ 2 * Lh ^ 3) := by sorry

/-- Theorem 6.1(ii): exact relativistic scaling crossover rigidity comparing `(3 / 8) * (e * Bsat * Rc * Lc / p0)` and `(2 / 3) * (e * Bsat / p0) ^ 2 * Lh ^ 3` against `crossoverRigidity Bsat Lh Rc Lc` (`=`, `<`, and `>` equivalences), given `0 < e, Bsat, p0, Rc, Lc, Lh`. -/
theorem law4_relativistic_crossover
    {e Bsat p0 Rc Lc Lh : ℝ}
    (he : 0 < e) (hBsat : 0 < Bsat) (hp0 : 0 < p0)
    (hRc : 0 < Rc) (hLc : 0 < Lc) (_hLh : 0 < Lh) :
    ((3 / 8 : ℝ) * (e * Bsat * Rc * Lc / p0) = (2 / 3 : ℝ) * (e * Bsat / p0) ^ 2 * Lh ^ 3 ↔
      p0 / e = crossoverRigidity Bsat Lh Rc Lc) ∧
    ((2 / 3 : ℝ) * (e * Bsat / p0) ^ 2 * Lh ^ 3 < (3 / 8 : ℝ) * (e * Bsat * Rc * Lc / p0) ↔
      crossoverRigidity Bsat Lh Rc Lc < p0 / e) ∧
    ((3 / 8 : ℝ) * (e * Bsat * Rc * Lc / p0) < (2 / 3 : ℝ) * (e * Bsat / p0) ^ 2 * Lh ^ 3 ↔
      p0 / e < crossoverRigidity Bsat Lh Rc Lc) := by sorry

/-! ## Theorem 7.1 (Section 7): Wave-Optical Resolution-Aberration-Coherence Variational Law -/

/-- Theorem 7.1(ii): 17-digit enclosure `0.34226922000980791 ≤ cSch Λ_probe ≤ 0.34226922000980793` and spherical probe-radius floor `cSch Λ_probe * Cs ^ (1 / 4) * lamdB ^ (3 / 4) ≤ σr`, given `0 < Cs, lamdB`, `k0 = 2 π / lamdB`, `0 ≤ σr, intQ2`, the exact-integer Bazley--Fox spectral enclosure `1.84503875455250748 ≤ Λ_probe ≤ 1.84503875455250760` (`hΛ_lo, hΛ_hi`), the variational identity `hσr_sq`, and the spectral lower bound `hspec : √(Cs / k0 ^ 3) * Λ_probe ≤ (1 / k0 ^ 2) * gradNormSq + intSph`. -/
theorem law5_spherical_floor_and_cSch_enclosure
    {Λ_probe σr Cs lamdB k0 Cc σδ gradNormSq intSph intQ2 : ℝ}
    (hΛ_lo : (184503875455250748 / 10 ^ 17 : ℝ) ≤ Λ_probe)
    (hΛ_hi : Λ_probe ≤ (184503875455250760 / 10 ^ 17 : ℝ))
    (hCs : 0 < Cs) (hlam : 0 < lamdB) (hk0 : k0 = 2 * Real.pi / lamdB)
    (hσr_nonneg : 0 ≤ σr)
    (hσr_sq : σr ^ 2 = probeVarFunctional k0 Cc σδ gradNormSq intSph intQ2)
    (hspec : Real.sqrt (Cs / k0 ^ 3) * Λ_probe ≤ (1 / k0 ^ 2) * gradNormSq + intSph)
    (hQ2_nonneg : 0 ≤ intQ2) :
    ((34226922000980791 / 10 ^ 17 : ℝ) ≤ cSch Λ_probe ∧
      cSch Λ_probe ≤ (34226922000980793 / 10 ^ 17 : ℝ)) ∧
    (cSch Λ_probe * Cs ^ (1 / 4 : ℝ) * lamdB ^ (3 / 4 : ℝ) ≤ σr) ∧
    (Cc ≠ 0 → σδ ≠ 0 → 0 < intQ2 →
      cSch Λ_probe * Cs ^ (1 / 4 : ℝ) * lamdB ^ (3 / 4 : ℝ) < σr) := by sorry

/-- Theorem 7.1(iii): wave-optical chromatic probe-radius floor `√(|Cc| * lamdB * σδ / π) ≤ σr` (valid for any pupil, including arbitrary energy-independent complex static phase plates, obeying `hσr_ge`), given `0 < lamdB`, `k0 = 2 π / lamdB`, `0 ≤ σδ, σr, gradNormSq, intQ2`, `(1 / k0 ^ 2) * gradNormSq + Cc ^ 2 * σδ ^ 2 * intQ2 ≤ σr ^ 2` (`hσr_ge`), and the 2D Heisenberg inequality `1 ≤ gradNormSq * intQ2` (`hHeisenberg`). -/
theorem law5_chromatic_floor
    {σr k0 lamdB Cc σδ gradNormSq intQ2 : ℝ}
    (hlam : 0 < lamdB) (hk0 : k0 = 2 * Real.pi / lamdB)
    (hσδ : 0 ≤ σδ) (hσr_nonneg : 0 ≤ σr)
    (hgrad_nonneg : 0 ≤ gradNormSq) (hintQ2_nonneg : 0 ≤ intQ2)
    (hσr_ge : (1 / k0 ^ 2) * gradNormSq + Cc ^ 2 * σδ ^ 2 * intQ2 ≤ σr ^ 2)
    (hHeisenberg : 1 ≤ gradNormSq * intQ2) :
    Real.sqrt (|Cc| * lamdB * σδ / Real.pi) ≤ σr := by sorry

/-- Theorem 7.1(iv): momentum-cancelling magnetic-length probe-radius floors, given `0 < hbar, e, Bsat, p0`, `lamdB = 2 π * hbar / p0`, `0 ≤ Φc, σδ, σr`, `Φc / larmorWavenumber e Bsat p0 ≤ Cc`, and chromatic floor `√(|Cc| * lamdB * σδ / π) ≤ σr` (unconditional on spherical aberration, so holding with arbitrary complex static phase plates); plus the spherical magnetic-length floor whenever `0 < Φs`, `0 < Λ_probe`, `Φs / larmorWavenumber e Bsat p0 ≤ Cs`, and `cSch Λ_probe * Cs ^ (1 / 4) * lamdB ^ (3 / 4) ≤ σr`. -/
theorem law5_magnetic_length_floors
    {hbar e Bsat p0 lamdB Cc Φc σδ σr : ℝ}
    (hhbar : 0 < hbar) (he : 0 < e) (hBsat : 0 < Bsat) (hp0 : 0 < p0)
    (hlam : lamdB = 2 * Real.pi * hbar / p0)
    (hΦc : 0 ≤ Φc) (hσδ : 0 ≤ σδ) (_hσr : 0 ≤ σr)
    (hCc_law1 : Φc / larmorWavenumber e Bsat p0 ≤ Cc)
    (hchrom : Real.sqrt (|Cc| * lamdB * σδ / Real.pi) ≤ σr) :
    (4 * Real.pi * (magneticLength hbar e Bsat) ^ 2 * Φc ≤ Cc * lamdB) ∧
    (2 * magneticLength hbar e Bsat * Real.sqrt (Φc * σδ) ≤ σr) ∧
    (Real.pi / 4 ≤ Φc → Real.sqrt Real.pi * magneticLength hbar e Bsat * Real.sqrt σδ ≤ σr) ∧
    (∀ {Cs Φs Λ_probe : ℝ}, 0 < Φs → 0 < Λ_probe →
      Φs / larmorWavenumber e Bsat p0 ≤ Cs →
      cSch Λ_probe * Cs ^ (1 / 4 : ℝ) * lamdB ^ (3 / 4 : ℝ) ≤ σr →
      cSch Λ_probe * (4 * Real.pi * Φs) ^ (1 / 4 : ℝ) *
        Real.sqrt (magneticLength hbar e Bsat * lamdB) ≤ σr) := by sorry

end ChargedParticleOptics
