-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ChargedParticleOptics.Defs
public import ChargedParticleOptics.Law1

/-!
# Law 1E: Relativistic Electrostatic Round-Lens Companion

Formalizes Theorem 3.2 (`thm:law1E`):
- Part (i): Pointwise positive-semidefiniteness and Schur complement
  `((6 γ² - 1) / (12 γ √U*)) (h')²` of `CcElecIntegrand`, strict positivity `C_c^{elec} > 0`,
  exact relativistic Picht transformation `u = (U*)^{1/4} h ⟹ u'' + T_rel u = 0`, and
  Picht-variable Schur complement `((6 γ² - 1) / (2 γ (γ² + 2) U*)) T_rel u²`
- Part (ii): Exact monotonicity of `(γ² + 2) / (U*)²` and `(6 γ² - 1) / (2 γ (γ² + 2) U*)`,
  relativistic Picht clear-bore floor (Eq. `eq:Cc_elec_floor`), field-free Bessel ramp bound,
  and non-relativistic limit `(5π / (6√3)) (U_o U_min / (U_max E_br)) (1 + |M|⁻² √(U_o / U_i))`
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace ChargedParticleOptics

/-- Theorem 3.2(i), pointwise Schur complement in `h'`:
for `ε ≥ 0` and `U > 0`, `CcElecIntegrand` dominates `((6 γ² - 1) / (12 γ √U*)) (h')² ≥ 0`. -/
theorem law1E_integrand_schur_h'
    {eps : ℝ} (heps : 0 ≤ eps) {U U' h h' : ℝ → ℝ} {z : ℝ} (hU : 0 < U z) :
    let u := relPotential eps (U z)
    let g := lorentzFactor eps (U z)
    0 ≤ (6 * g ^ 2 - 1) / (12 * g * Real.sqrt u) * (h' z) ^ 2 ∧
    (6 * g ^ 2 - 1) / (12 * g * Real.sqrt u) * (h' z) ^ 2 ≤
      CcElecIntegrand eps U U' h h' z := by
  dsimp only
  unfold CcElecIntegrand
  dsimp only
  set u := relPotential eps (U z)
  set g := lorentzFactor eps (U z)
  have hu : 0 < u := mul_pos hU (by nlinarith)
  have hg : 1 ≤ g := by simp only [g, lorentzFactor]; nlinarith
  have hg_pos : 0 < g := by linarith
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  constructor
  · have h6g : 0 < 6 * g ^ 2 - 1 := by nlinarith
    positivity
  · have hdiff :
        g / (2 * Real.sqrt u) * (h' z) ^ 2 -
          U' z / (4 * (Real.sqrt u * u)) * h z * h' z +
          3 * g * (U' z) ^ 2 / (16 * (Real.sqrt u * u ^ 2)) * (h z) ^ 2 -
        (6 * g ^ 2 - 1) / (12 * g * Real.sqrt u) * (h' z) ^ 2 =
        (1 / (12 * g * Real.sqrt u)) * (h' z - (3 * g * U' z / (2 * u)) * h z) ^ 2 := by
      field_simp [hu.ne', hg_pos.ne', hsu.ne']
      ring
    have hsq_nn : 0 ≤ (1 / (12 * g * Real.sqrt u)) *
        (h' z - (3 * g * U' z / (2 * u)) * h z) ^ 2 := by
      positivity
    linarith

/-- Theorem 3.2(i), strict positivity: for `z_o < z_i`, `ε ≥ 0`, `U > 0` continuous with `h'(z_o) = 1`,
`C_c^{elec} > 0`. -/
theorem law1E_Cc_pos
    {z_o z_i eps : ℝ} (hzi : z_o < z_i) (heps : 0 ≤ eps)
    {U U' h h' : ℝ → ℝ}
    (hU_pos : ∀ z ∈ Icc z_o z_i, 0 < U z)
    (hU_cont : ContinuousOn U (Icc z_o z_i))
    (hU'_cont : ContinuousOn U' (Icc z_o z_i))
    (hh_cont : ContinuousOn h (Icc z_o z_i))
    (hh'_cont : ContinuousOn h' (Icc z_o z_i))
    (h'zo : h' z_o = 1) :
    0 < CcElec eps (U z_o) U U' h h' z_o z_i := by
  unfold CcElec
  have hUo : 0 < U z_o := hU_pos z_o (left_mem_Icc.mpr hzi.le)
  have huo : 0 < relPotential eps (U z_o) := by
    unfold relPotential; exact mul_pos hUo (by nlinarith)
  have hgo : 0 < lorentzFactor eps (U z_o) := by unfold lorentzFactor; nlinarith
  have hpref : 0 < Real.sqrt (relPotential eps (U z_o)) / lorentzFactor eps (U z_o) :=
    div_pos (Real.sqrt_pos.mpr huo) hgo
  refine mul_pos hpref ?_
  have hcont : ContinuousOn (CcElecIntegrand eps U U' h h') (Icc z_o z_i) := by
    unfold CcElecIntegrand relPotential lorentzFactor
    have hu_cont : ContinuousOn (fun z => U z * (1 + eps * U z)) (Icc z_o z_i) :=
      hU_cont.mul (continuousOn_const.add (continuousOn_const.mul hU_cont))
    have hg_cont : ContinuousOn (fun z => 1 + 2 * eps * U z) (Icc z_o z_i) :=
      continuousOn_const.add (continuousOn_const.mul hU_cont)
    have hsu_cont : ContinuousOn (fun z => Real.sqrt (U z * (1 + eps * U z))) (Icc z_o z_i) :=
      hu_cont.sqrt
    have hu_ne : ∀ z ∈ Icc z_o z_i, U z * (1 + eps * U z) ≠ 0 := fun z hz =>
      (mul_pos (hU_pos z hz) (by nlinarith [hU_pos z hz])).ne'
    have hsu_ne : ∀ z ∈ Icc z_o z_i, Real.sqrt (U z * (1 + eps * U z)) ≠ 0 := fun z hz =>
      (Real.sqrt_pos.mpr (mul_pos (hU_pos z hz) (by nlinarith [hU_pos z hz]))).ne'
    refine ((hg_cont.div (continuousOn_const.mul hsu_cont) fun z hz =>
        mul_ne_zero two_ne_zero (hsu_ne z hz)).mul (hh'_cont.pow 2)).sub ?_ |>.add ?_
    · exact ((hU'_cont.div (continuousOn_const.mul (hsu_cont.mul hu_cont)) fun z hz =>
        mul_ne_zero (by norm_num) (mul_ne_zero (hsu_ne z hz) (hu_ne z hz))).mul hh_cont).mul
        hh'_cont
    · exact (((continuousOn_const.mul hg_cont).mul (hU'_cont.pow 2)).div
        (continuousOn_const.mul (hsu_cont.mul (hu_cont.pow 2))) fun z hz =>
        mul_ne_zero (by norm_num) (mul_ne_zero (hsu_ne z hz) (pow_ne_zero 2 (hu_ne z hz)))).mul
        (hh_cont.pow 2)
  have hnn : ∀ z ∈ Icc z_o z_i, 0 ≤ CcElecIntegrand eps U U' h h' z := fun z hz =>
    le_trans (law1E_integrand_schur_h' (U' := U') (h := h) heps (hU_pos z hz)).1
      (law1E_integrand_schur_h' (U' := U') (h := h) heps (hU_pos z hz)).2
  have hpos_zo : 0 < CcElecIntegrand eps U U' h h' z_o := by
    have hsch := (law1E_integrand_schur_h' (U' := U') (h := h) (h' := h') heps hUo).2
    have h6g : 0 < 6 * (lorentzFactor eps (U z_o)) ^ 2 - 1 := by
      have : 1 ≤ lorentzFactor eps (U z_o) := by unfold lorentzFactor; nlinarith
      nlinarith
    have hstrict : 0 < (6 * (lorentzFactor eps (U z_o)) ^ 2 - 1) /
        (12 * lorentzFactor eps (U z_o) * Real.sqrt (relPotential eps (U z_o))) * (h' z_o) ^ 2 := by
      rw [h'zo]; positivity
    linarith
  exact intervalIntegral.integral_pos hzi hcont (fun z hz => hnn z (Ioc_subset_Icc_self hz))
    ⟨z_o, left_mem_Icc.mpr hzi.le, hpos_zo⟩

/-- Theorem 3.2(i)–(ii), Picht transformation identity:
if `p₀(z) = √(2 m e U*(z))` and `h` solves `(p₀ h')' + (p₀ γ U'' / (4 U*)) h = 0`, then
the Picht variable `u(z) = (U*(z))^{1/4} h(z)` solves `u'' + T_rel u = 0`. -/
theorem law1E_picht_ode
    {eps : ℝ} (heps : 0 ≤ eps) {z : ℝ}
    {U U' U'' h h' h'' : ℝ → ℝ}
    (hU : 0 < U z)
    (hdU : HasDerivAt U (U' z) z) (hdU' : HasDerivAt U' (U'' z) z)
    (hdh : HasDerivAt h (h' z) z) (hdh' : HasDerivAt h' (h'' z) z)
    (hode : h'' z + (lorentzFactor eps (U z) * U' z / (2 * relPotential eps (U z))) * h' z +
      (lorentzFactor eps (U z) * U'' z / (4 * relPotential eps (U z))) * h z = 0) :
    let u := fun t => Real.sqrt (Real.sqrt (relPotential eps (U t))) * h t
    let u' := fun t => Real.sqrt (Real.sqrt (relPotential eps (U t))) *
      (h' t + lorentzFactor eps (U t) * U' t / (4 * relPotential eps (U t)) * h t)
    HasDerivAt u (u' z) z ∧
    HasDerivAt u' (-pichtPotential eps (U z) (U' z) * u z) z := by
  dsimp only
  set f := fun t => relPotential eps (U t)
  have hf_pos : 0 < f z := by
    simp only [f, relPotential]; exact mul_pos hU (by nlinarith)
  have hsf_pos : 0 < Real.sqrt (f z) := Real.sqrt_pos.mpr hf_pos
  have hqf_pos : 0 < Real.sqrt (Real.sqrt (f z)) := Real.sqrt_pos.mpr hsf_pos
  have hdf : HasDerivAt f (lorentzFactor eps (U z) * U' z) z := by
    have h1 : HasDerivAt (fun t => U t * (1 + eps * U t))
        (U' z * (1 + eps * U z) + U z * (0 + eps * U' z)) z :=
      hdU.mul ((hasDerivAt_const z (1 : ℝ)).add (hdU.const_mul eps))
    have hval : U' z * (1 + eps * U z) + U z * (0 + eps * U' z) =
        lorentzFactor eps (U z) * U' z := by unfold lorentzFactor; ring
    simpa only [f, relPotential, hval] using h1
  have hsqrt_deriv : ∀ {φ : ℝ → ℝ} {φ' t : ℝ}, HasDerivAt φ φ' t → 0 < φ t →
      HasDerivAt (fun x => Real.sqrt (φ x)) (φ' / (2 * Real.sqrt (φ t))) t := by
    intro φ φ' t hφ hφp
    have h1 := hφ.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hφp.ne')
    have hfun : (fun x => (φ x) ^ (1 / 2 : ℝ)) = fun x => Real.sqrt (φ x) := by
      funext x; exact (Real.sqrt_eq_rpow (φ x)).symm
    rw [hfun] at h1
    have hval : φ' * (1 / 2 : ℝ) * (φ t) ^ ((1 / 2 : ℝ) - 1) = φ' / (2 * Real.sqrt (φ t)) := by
      have hneg : (φ t) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (φ t))⁻¹ := by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hφp.le,
            ← Real.sqrt_eq_rpow]
      rw [hneg]; field_simp [(Real.sqrt_pos.mpr hφp).ne']
    rwa [hval] at h1
  have hdsf : HasDerivAt (fun t => Real.sqrt (f t))
      (lorentzFactor eps (U z) * U' z / (2 * Real.sqrt (f z))) z :=
    hsqrt_deriv hdf hf_pos
  have hdqf : HasDerivAt (fun t => Real.sqrt (Real.sqrt (f t)))
      (lorentzFactor eps (U z) * U' z / (4 * f z) * Real.sqrt (Real.sqrt (f z))) z := by
    have h1 := hsqrt_deriv hdsf hsf_pos
    have hval : lorentzFactor eps (U z) * U' z / (2 * Real.sqrt (f z)) /
        (2 * Real.sqrt (Real.sqrt (f z))) =
        lorentzFactor eps (U z) * U' z / (4 * f z) * Real.sqrt (Real.sqrt (f z)) := by
      have hsq1 : Real.sqrt (Real.sqrt (f z)) ^ 2 = Real.sqrt (f z) := Real.sq_sqrt hsf_pos.le
      have hsq2 : Real.sqrt (f z) ^ 2 = f z := Real.sq_sqrt hf_pos.le
      field_simp [hf_pos.ne', hsf_pos.ne', hqf_pos.ne']
      rw [hsq1]
      linear_combination -4 * lorentzFactor eps (U z) * U' z * hsq2
    rwa [hval] at h1
  have hdu : HasDerivAt (fun t => Real.sqrt (Real.sqrt (f t)) * h t)
      (Real.sqrt (Real.sqrt (f z)) *
        (h' z + lorentzFactor eps (U z) * U' z / (4 * f z) * h z)) z := by
    have h1 := hdqf.mul hdh
    have hval : lorentzFactor eps (U z) * U' z / (4 * f z) * Real.sqrt (Real.sqrt (f z)) * h z +
        Real.sqrt (Real.sqrt (f z)) * h' z =
        Real.sqrt (Real.sqrt (f z)) *
          (h' z + lorentzFactor eps (U z) * U' z / (4 * f z) * h z) := by ring
    rwa [hval] at h1
  refine ⟨hdu, ?_⟩
  have hdg : HasDerivAt (fun t => lorentzFactor eps (U t)) (2 * eps * U' z) z := by
    have h1 : HasDerivAt (fun t => 1 + 2 * eps * U t) (0 + 2 * eps * U' z) z :=
      (hasDerivAt_const z (1 : ℝ)).add (hdU.const_mul (2 * eps))
    simpa only [lorentzFactor, zero_add] using h1
  have hd_num : HasDerivAt (fun t => lorentzFactor eps (U t) * U' t)
      (2 * eps * U' z * U' z + lorentzFactor eps (U z) * U'' z) z :=
    hdg.mul hdU'
  have hd_den : HasDerivAt (fun t => 4 * f t) (4 * (lorentzFactor eps (U z) * U' z)) z :=
    hdf.const_mul 4
  have hd_quot : HasDerivAt (fun t => lorentzFactor eps (U t) * U' t / (4 * f t))
      (((2 * eps * U' z * U' z + lorentzFactor eps (U z) * U'' z) * (4 * f z) -
        lorentzFactor eps (U z) * U' z * (4 * (lorentzFactor eps (U z) * U' z))) /
        (4 * f z) ^ 2) z :=
    hd_num.div hd_den (mul_ne_zero (by norm_num) hf_pos.ne')
  have hd_inner : HasDerivAt
      (fun t => h' t + lorentzFactor eps (U t) * U' t / (4 * f t) * h t)
      (h'' z +
        (((2 * eps * U' z * U' z + lorentzFactor eps (U z) * U'' z) * (4 * f z) -
          lorentzFactor eps (U z) * U' z * (4 * (lorentzFactor eps (U z) * U' z))) /
          (4 * f z) ^ 2 * h z +
         lorentzFactor eps (U z) * U' z / (4 * f z) * h' z)) z :=
    hdh'.add (hd_quot.mul hdh)
  have hdu' := hdqf.mul hd_inner
  have hrel_id : (lorentzFactor eps (U z)) ^ 2 - 1 = 4 * eps * f z := by
    simp only [f, relPotential, lorentzFactor]; ring
  have hval : lorentzFactor eps (U z) * U' z / (4 * f z) * Real.sqrt (Real.sqrt (f z)) *
      (h' z + lorentzFactor eps (U z) * U' z / (4 * f z) * h z) +
      Real.sqrt (Real.sqrt (f z)) *
        (h'' z +
          (((2 * eps * U' z * U' z + lorentzFactor eps (U z) * U'' z) * (4 * f z) -
            lorentzFactor eps (U z) * U' z * (4 * (lorentzFactor eps (U z) * U' z))) /
            (4 * f z) ^ 2 * h z +
           lorentzFactor eps (U z) * U' z / (4 * f z) * h' z)) =
      -pichtPotential eps (U z) (U' z) * (Real.sqrt (Real.sqrt (f z)) * h z) := by
    unfold pichtPotential
    have hh'' : h'' z = -(lorentzFactor eps (U z) * U' z / (2 * f z)) * h' z -
        (lorentzFactor eps (U z) * U'' z / (4 * f z)) * h z := by
      simp only [f] at *; linarith
    rw [hh'']
    change _ = -((lorentzFactor eps (U z) ^ 2 + 2) / (16 * (f z) ^ 2) * U' z ^ 2) *
      (Real.sqrt (Real.sqrt (f z)) * h z)
    field_simp [hf_pos.ne']
    linear_combination -64 * (U' z) ^ 2 * h z * hrel_id
  rwa [hval] at hdu'

/-- Theorem 3.2(ii), pointwise Schur complement in the Picht variable `u = (U*)^{1/4} h`:
`CcElecIntegrand ≥ ((6 γ² - 1) / (2 γ (γ² + 2) U*)) T_rel u²`. -/
theorem law1E_integrand_schur_picht
    {eps : ℝ} (heps : 0 ≤ eps) {U U' h h' : ℝ → ℝ} {z : ℝ} (hU : 0 < U z) :
    let uStar := relPotential eps (U z)
    let g := lorentzFactor eps (U z)
    let u := Real.sqrt (Real.sqrt uStar) * h z
    (6 * g ^ 2 - 1) / (2 * g * (g ^ 2 + 2) * uStar) *
      pichtPotential eps (U z) (U' z) * u ^ 2 ≤
      CcElecIntegrand eps U U' h h' z := by
  dsimp only
  unfold CcElecIntegrand pichtPotential
  dsimp only
  set uStar := relPotential eps (U z)
  set g := lorentzFactor eps (U z)
  have hu : 0 < uStar := by simp only [uStar, relPotential]; exact mul_pos hU (by nlinarith)
  have hg : 1 ≤ g := by simp only [g, lorentzFactor]; nlinarith
  have hg_pos : 0 < g := by linarith
  have hg2_pos : 0 < g ^ 2 + 2 := by positivity
  have hsu : 0 < Real.sqrt uStar := Real.sqrt_pos.mpr hu
  have hu_sq : (Real.sqrt (Real.sqrt uStar) * h z) ^ 2 = Real.sqrt uStar * (h z) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hsu.le]
  rw [hu_sq]
  have hdiff :
      g / (2 * Real.sqrt uStar) * (h' z) ^ 2 -
        U' z / (4 * (Real.sqrt uStar * uStar)) * h z * h' z +
        3 * g * (U' z) ^ 2 / (16 * (Real.sqrt uStar * uStar ^ 2)) * (h z) ^ 2 -
      (6 * g ^ 2 - 1) / (2 * g * (g ^ 2 + 2) * uStar) *
        ((g ^ 2 + 2) / (16 * uStar ^ 2) * (U' z) ^ 2) * (Real.sqrt uStar * (h z) ^ 2) =
      g / (2 * Real.sqrt uStar) * (h' z - U' z / (4 * g * uStar) * h z) ^ 2 := by
    have hsu_sq : Real.sqrt uStar ^ 2 = uStar := Real.sq_sqrt hu.le
    field_simp [hu.ne', hg_pos.ne', hg2_pos.ne', hsu.ne']
    rw [hsu_sq]
    ring
  have hsq_nn : 0 ≤ g / (2 * Real.sqrt uStar) * (h' z - U' z / (4 * g * uStar) * h z) ^ 2 := by
    positivity
  linarith

/-- Theorem 3.2(ii), strict monotonicity of the two relativistic electrostatic coefficients in `U > 0`:
both `U ↦ (γ² + 2) / (U*)²` and `U ↦ (6 γ² - 1) / (2 γ (γ² + 2) U*)` are antitone on `(0, ∞)`. -/
theorem law1E_relativistic_monotonicity
    {eps U1 U2 : ℝ} (heps : 0 ≤ eps) (hU1 : 0 < U1) (h12 : U1 ≤ U2) :
    ((lorentzFactor eps U2) ^ 2 + 2) / (relPotential eps U2) ^ 2 ≤
      ((lorentzFactor eps U1) ^ 2 + 2) / (relPotential eps U1) ^ 2 ∧
    (6 * (lorentzFactor eps U2) ^ 2 - 1) /
      (2 * lorentzFactor eps U2 * ((lorentzFactor eps U2) ^ 2 + 2) * relPotential eps U2) ≤
    (6 * (lorentzFactor eps U1) ^ 2 - 1) /
      (2 * lorentzFactor eps U1 * ((lorentzFactor eps U1) ^ 2 + 2) * relPotential eps U1) := by
  have hU2 : 0 < U2 := lt_of_lt_of_le hU1 h12
  set d := U2 - U1
  have hd : 0 ≤ d := sub_nonneg.mpr h12
  have hU2_eq : U2 = U1 + d := by ring
  set u1 := relPotential eps U1
  set u2 := relPotential eps U2
  set g1 := lorentzFactor eps U1
  set g2 := lorentzFactor eps U2
  have hu1 : 0 < u1 := by simp only [u1, relPotential]; exact mul_pos hU1 (by nlinarith)
  have hu2 : 0 < u2 := by simp only [u2, relPotential]; exact mul_pos hU2 (by nlinarith)
  have hg1 : 1 ≤ g1 := by simp only [g1, lorentzFactor]; nlinarith
  have hg2 : 1 ≤ g2 := by simp only [g2, lorentzFactor]; nlinarith
  have hdg : 0 ≤ g2 - g1 := by simp only [g1, g2, lorentzFactor]; nlinarith
  have hdu : 0 ≤ u2 - u1 := by
    simp only [u1, u2, relPotential, hU2_eq]
    have h1 : 0 ≤ d * (1 + eps * (2 * U1 + d)) := by positivity
    linarith
  have hrel1 : g1 ^ 2 - 1 = 4 * eps * u1 := by simp only [g1, u1, lorentzFactor, relPotential]; ring
  have hrel2 : g2 ^ 2 - 1 = 4 * eps * u2 := by simp only [g2, u2, lorentzFactor, relPotential]; ring
  constructor
  · rw [div_le_div_iff₀ (sq_pos_of_pos hu2) (sq_pos_of_pos hu1)]
    -- (g2^2 + 2) u1^2 ≤ (g1^2 + 2) u2^2
    -- Using g_i^2 + 2 = 3 + 4 eps u_i:
    -- (3 + 4 eps u2) u1^2 ≤ (3 + 4 eps u1) u2^2 ↔ 3 (u2^2 - u1^2) + 4 eps u1 u2 (u2 - u1) ≥ 0!
    have h1 : g1 ^ 2 + 2 = 3 + 4 * eps * u1 := by linarith
    have h2 : g2 ^ 2 + 2 = 3 + 4 * eps * u2 := by linarith
    rw [h1, h2]
    have hdiff : (3 + 4 * eps * u1) * u2 ^ 2 - (3 + 4 * eps * u2) * u1 ^ 2 =
        (u2 - u1) * (3 * (u2 + u1) + 4 * eps * u1 * u2) := by ring
    have hpos : 0 ≤ (u2 - u1) * (3 * (u2 + u1) + 4 * eps * u1 * u2) := by positivity
    linarith
  · have hden1 : 0 < 2 * g1 * (g1 ^ 2 + 2) * u1 := by positivity
    have hden2 : 0 < 2 * g2 * (g2 ^ 2 + 2) * u2 := by positivity
    rw [div_le_div_iff₀ hden2 hden1]
    have hdiff :
        (6 * g1 ^ 2 - 1) * (2 * g2 * (g2 ^ 2 + 2) * u2) -
        (6 * g2 ^ 2 - 1) * (2 * g1 * (g1 ^ 2 + 2) * u1) =
        d * 30 +
        eps * U1 * d * 260 + eps * d ^ 2 * 130 +
        eps ^ 2 * U1 * d ^ 2 * 1140 + eps ^ 2 * U1 ^ 2 * d * 1140 + eps ^ 2 * d ^ 3 * 220 +
        eps ^ 3 * U1 * d ^ 3 * 1856 + eps ^ 3 * U1 ^ 2 * d ^ 2 * 4368 +
          eps ^ 3 * U1 ^ 3 * d * 2912 + eps ^ 3 * d ^ 4 * 200 +
        eps ^ 4 * U1 * d ^ 4 * 1360 + eps ^ 4 * U1 ^ 2 * d ^ 3 * 5696 +
          eps ^ 4 * U1 ^ 3 * d ^ 2 * 8672 + eps ^ 4 * U1 ^ 4 * d * 4336 + eps ^ 4 * d ^ 5 * 80 +
        eps ^ 5 * U1 * d ^ 5 * 384 + eps ^ 5 * U1 ^ 2 * d ^ 4 * 2880 +
          eps ^ 5 * U1 ^ 3 * d ^ 3 * 7680 + eps ^ 5 * U1 ^ 4 * d ^ 2 * 8640 +
          eps ^ 5 * U1 ^ 5 * d * 3456 +
        eps ^ 6 * U1 ^ 2 * d ^ 5 * 384 + eps ^ 6 * U1 ^ 3 * d ^ 4 * 1920 +
          eps ^ 6 * U1 ^ 4 * d ^ 3 * 3840 + eps ^ 6 * U1 ^ 5 * d ^ 2 * 3456 +
          eps ^ 6 * U1 ^ 6 * d * 1152 := by
      simp only [u1, u2, g1, g2, relPotential, lorentzFactor, hU2_eq]
      ring
    have hpos : 0 ≤ (6 * g1 ^ 2 - 1) * (2 * g2 * (g2 ^ 2 + 2) * u2) -
        (6 * g2 ^ 2 - 1) * (2 * g1 * (g1 ^ 2 + 2) * u1) := by
      rw [hdiff]; positivity
    linarith

/-- Theorem 3.2(ii), Eq. `eq:Cc_elec_floor`: Exact relativistic Picht clear-bore chromatic floor
for finite real imaging. -/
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
      CcElec eps Uo U U' h h' z_o z_i := by
  dsimp only
  set Uo := U z_o
  set Ui := U z_i
  set gmax := lorentzFactor eps Umax
  set kEmax := kappaEMax eps Umin Ebr
  have hU_cont : ContinuousOn U (Icc z_o z_i) := fun z hz => (hdU z hz).continuousAt.continuousWithinAt
  have hh_cont : ContinuousOn h (Icc z_o z_i) := fun z hz => (hdh z hz).continuousAt.continuousWithinAt
  have hU_pos : ∀ z ∈ Icc z_o z_i, 0 < U z := fun z hz => lt_of_lt_of_le hUmin (hU_bounds z hz).1
  have hUmax : 0 < Umax := lt_of_lt_of_le (hU_pos z_o (left_mem_Icc.mpr hzi.le))
    (hU_bounds z_o (left_mem_Icc.mpr hzi.le)).2
  have huo_pos : 0 < relPotential eps Uo := by
    unfold relPotential; exact mul_pos (hU_pos z_o (left_mem_Icc.mpr hzi.le)) (by nlinarith [hU_pos z_o (left_mem_Icc.mpr hzi.le)])
  have hui_pos : 0 < relPotential eps Ui := by
    unfold relPotential; exact mul_pos (hU_pos z_i (right_mem_Icc.mpr hzi.le)) (by nlinarith [hU_pos z_i (right_mem_Icc.mpr hzi.le)])
  have hgo_pos : 0 < lorentzFactor eps Uo := by
    unfold lorentzFactor; nlinarith [hU_pos z_o (left_mem_Icc.mpr hzi.le)]
  have hsuo_pos : 0 < Real.sqrt (relPotential eps Uo) := Real.sqrt_pos.mpr huo_pos
  have hquo_pos : 0 < Real.sqrt (Real.sqrt (relPotential eps Uo)) := Real.sqrt_pos.mpr hsuo_pos
  have hsui_pos : 0 < Real.sqrt (relPotential eps Ui) := Real.sqrt_pos.mpr hui_pos
  have humin_pos : 0 < relPotential eps Umin := by unfold relPotential; exact mul_pos hUmin (by nlinarith)
  have hkEmax_pos : 0 < kEmax := by
    simp only [kEmax, kappaEMax]
    have : 0 < (lorentzFactor eps Umin) ^ 2 + 2 := by positivity
    positivity
  -- Define normalized Picht ray v(z) = (U*_o)^(-1/4) (U*(z))^(1/4) h(z)
  set c0 := (Real.sqrt (Real.sqrt (relPotential eps Uo)))⁻¹
  set v := fun z => c0 * (Real.sqrt (Real.sqrt (relPotential eps (U z))) * h z)
  set v' := fun z => c0 * (Real.sqrt (Real.sqrt (relPotential eps (U z))) *
    (h' z + lorentzFactor eps (U z) * U' z / (4 * relPotential eps (U z)) * h z))
  set v'' := fun z => -pichtPotential eps (U z) (U' z) * v z
  set κP := fun z => Real.sqrt (pichtPotential eps (U z) (U' z))
  have hT_nn : ∀ z ∈ Icc z_o z_i, 0 ≤ pichtPotential eps (U z) (U' z) := fun z hz => by
    unfold pichtPotential
    have : 0 < relPotential eps (U z) := by
      unfold relPotential; exact mul_pos (hU_pos z hz) (by nlinarith [hU_pos z hz])
    positivity
  have hκP_sq : ∀ z ∈ Icc z_o z_i, (κP z) ^ 2 = pichtPotential eps (U z) (U' z) := fun z hz =>
    Real.sq_sqrt (hT_nn z hz)
  have hv_d : ∀ z ∈ Icc z_o z_i, HasDerivAt v (v' z) z := fun z hz =>
    ((law1E_picht_ode heps (hU_pos z hz) (hdU z hz) (hdU' z hz) (hdh z hz) (hdh' z hz) (hode z hz)).1).const_mul c0
  have hv'_d : ∀ z ∈ Icc z_o z_i, HasDerivAt v' (v'' z) z := fun z hz => by
    have h2 := ((law1E_picht_ode heps (hU_pos z hz) (hdU z hz) (hdU' z hz) (hdh z hz) (hdh' z hz) (hode z hz)).2).const_mul c0
    have hval : c0 * (-pichtPotential eps (U z) (U' z) *
        (Real.sqrt (Real.sqrt (relPotential eps (U z))) * h z)) = v'' z := by
      simp only [v'', v]; ring
    rwa [hval] at h2
  have hv_ode : ∀ z ∈ Icc z_o z_i, v'' z + (κP z) ^ 2 * v z = 0 := fun z hz => by
    simp only [v'']; rw [hκP_sq z hz]; ring
  have huStar_cont : ContinuousOn (fun z => relPotential eps (U z)) (Icc z_o z_i) := by
    unfold relPotential; exact hU_cont.mul (continuousOn_const.add (continuousOn_const.mul hU_cont))
  have hg_cont : ContinuousOn (fun z => lorentzFactor eps (U z)) (Icc z_o z_i) := by
    unfold lorentzFactor; exact continuousOn_const.add (continuousOn_const.mul hU_cont)
  have huStar_ne : ∀ z ∈ Icc z_o z_i, relPotential eps (U z) ≠ 0 := fun z hz => by
    unfold relPotential; exact (mul_pos (hU_pos z hz) (by nlinarith [hU_pos z hz])).ne'
  have hT_cont : ContinuousOn (fun z => pichtPotential eps (U z) (U' z)) (Icc z_o z_i) := by
    unfold pichtPotential
    exact (((hg_cont.pow 2).add continuousOn_const).div
      (continuousOn_const.mul (huStar_cont.pow 2)) fun z hz =>
      mul_ne_zero (by norm_num) (pow_ne_zero 2 (huStar_ne z hz))).mul (hU'_cont.pow 2)
  have hκP_cont : ContinuousOn κP (Icc z_o z_i) := hT_cont.sqrt
  have hv'_cont : ContinuousOn v' (Icc z_o z_i) := by
    refine continuousOn_const.mul (huStar_cont.sqrt.sqrt.mul (hh'_cont.add ?_))
    exact ((hg_cont.mul hU'_cont).div (continuousOn_const.mul huStar_cont) fun z hz =>
      mul_ne_zero (by norm_num) (huStar_ne z hz)).mul hh_cont
  have hκP_bound : ∀ z ∈ Icc z_o z_i, |κP z| ≤ kEmax := fun z hz => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have hmono := (law1E_relativistic_monotonicity heps hUmin (hU_bounds z hz).1).1
    have hsq : pichtPotential eps (U z) (U' z) ≤ kEmax ^ 2 := by
      unfold pichtPotential
      simp only [kEmax, kappaEMax]
      have h1 : (lorentzFactor eps (U z) ^ 2 + 2) / (16 * relPotential eps (U z) ^ 2) * (U' z) ^ 2 ≤
          ((lorentzFactor eps Umin) ^ 2 + 2) / (16 * relPotential eps Umin ^ 2) * Ebr ^ 2 := by
        have hU'2 : (U' z) ^ 2 ≤ Ebr ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hE_wall z hz) 2
        have hcoef_le : (lorentzFactor eps (U z) ^ 2 + 2) / (16 * relPotential eps (U z) ^ 2) ≤
            ((lorentzFactor eps Umin) ^ 2 + 2) / (16 * relPotential eps Umin ^ 2) := by
          have := div_le_div_of_nonneg_right hmono (by norm_num : (0 : ℝ) ≤ 16)
          linarith [show (lorentzFactor eps (U z) ^ 2 + 2) / relPotential eps (U z) ^ 2 / 16 =
            (lorentzFactor eps (U z) ^ 2 + 2) / (16 * relPotential eps (U z) ^ 2) by ring,
            show (lorentzFactor eps Umin ^ 2 + 2) / relPotential eps Umin ^ 2 / 16 =
            (lorentzFactor eps Umin ^ 2 + 2) / (16 * relPotential eps Umin ^ 2) by ring]
        exact mul_le_mul hcoef_le hU'2 (sq_nonneg _) (by positivity)
      refine le_trans h1 (le_of_eq ?_)
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]; ring
    exact (Real.sqrt_le_iff).mpr ⟨hkEmax_pos.le, hsq⟩
  have hv_zo : v z_o = 0 := by simp [v, hzo]
  have hv'_zo : v' z_o = 1 := by
    simp only [v', hzo, h'zo, mul_zero, add_zero, mul_one, c0, Uo]
    exact inv_mul_cancel₀ hquo_pos.ne'
  have hv_zi : v z_i = 0 := by simp [v, hzi0]
  have hv'_zi_sq : |v' z_i| ^ 2 =
      (Real.sqrt (relPotential eps Ui) * |h' z_i| / Real.sqrt (relPotential eps Uo)) ^ 2 *
        Real.sqrt (relPotential eps Uo / relPotential eps Ui) := by
    simp only [v', hzi0, mul_zero, add_zero, c0]
    change |((Real.sqrt (Real.sqrt (relPotential eps Uo)))⁻¹ *
        (Real.sqrt (Real.sqrt (relPotential eps Ui)) * h' z_i))| ^ 2 = _
    rw [sq_abs, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hsuo_pos.le, Real.sq_sqrt hsui_pos.le,
        Real.sqrt_div huo_pos.le, div_pow, mul_pow, sq_abs]
    field_simp [huo_pos.ne', hui_pos.ne', hsuo_pos.ne', hsui_pos.ne']
  have hCc_v := law1_Cc_floor_finite_image_c0 hzi hkEmax_pos hv_d hv'_d hv_ode hκP_cont hv'_cont
    hκP_bound hv_zo hv'_zo hv_zi
  -- Relate CcRound κP v z_o z_i to CcElec
  set Cmin := (6 * gmax ^ 2 - 1) / (2 * gmax * (gmax ^ 2 + 2) * relPotential eps Umax)
  have hCmin_nn : 0 ≤ Cmin := by
    simp only [Cmin, gmax]
    have hg1 : 1 ≤ lorentzFactor eps Umax := by unfold lorentzFactor; nlinarith
    have hu_max : 0 < relPotential eps Umax := by unfold relPotential; exact mul_pos hUmax (by nlinarith)
    have h6g : 0 < 6 * (lorentzFactor eps Umax) ^ 2 - 1 := by nlinarith
    positivity
  have hv_cont : ContinuousOn v (Icc z_o z_i) := fun z hz => (hv_d z hz).continuousAt.continuousWithinAt
  have hpt : ∀ z ∈ Icc z_o z_i,
      Cmin * Real.sqrt (relPotential eps Uo) * ((κP z) ^ 2 * (v z) ^ 2) ≤
        CcElecIntegrand eps U U' h h' z := by
    intro z hz
    have hsch := law1E_integrand_schur_picht (U' := U') (h := h) (h' := h') heps (hU_pos z hz)
    have hmono := (law1E_relativistic_monotonicity heps (hU_pos z hz) (hU_bounds z hz).2).2
    have hsq_u : Real.sqrt (relPotential eps Uo) * (v z) ^ 2 =
        (Real.sqrt (Real.sqrt (relPotential eps (U z))) * h z) ^ 2 := by
      simp only [v, c0]
      rw [mul_pow, inv_pow, Real.sq_sqrt hsuo_pos.le]
      field_simp [hsuo_pos.ne']
    rw [hκP_sq z hz]
    have hrew : Cmin * Real.sqrt (relPotential eps Uo) * (pichtPotential eps (U z) (U' z) * (v z) ^ 2) =
        Cmin * pichtPotential eps (U z) (U' z) * (Real.sqrt (Real.sqrt (relPotential eps (U z))) * h z) ^ 2 := by
      rw [← hsq_u]; ring
    rw [hrew]
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmono (hT_nn z hz)) (sq_nonneg _)) hsch
  have iL : IntervalIntegrable
      (fun z => Cmin * Real.sqrt (relPotential eps Uo) * ((κP z) ^ 2 * (v z) ^ 2)) volume z_o z_i :=
    ((((hκP_cont.pow 2).mul (hv_cont.pow 2)).const_mul _)).intervalIntegrable_of_Icc hzi.le
  have iR : IntervalIntegrable (CcElecIntegrand eps U U' h h') volume z_o z_i := by
    unfold CcElecIntegrand
    have hsu_ne : ∀ z ∈ Icc z_o z_i, Real.sqrt (relPotential eps (U z)) ≠ 0 := fun z hz =>
      (Real.sqrt_pos.mpr (by unfold relPotential; exact mul_pos (hU_pos z hz) (by nlinarith [hU_pos z hz]))).ne'
    have hc : ContinuousOn (fun z =>
        lorentzFactor eps (U z) / (2 * Real.sqrt (relPotential eps (U z))) * h' z ^ 2 -
          U' z / (4 * (Real.sqrt (relPotential eps (U z)) * relPotential eps (U z))) * h z * h' z +
          3 * lorentzFactor eps (U z) * U' z ^ 2 /
            (16 * (Real.sqrt (relPotential eps (U z)) * relPotential eps (U z) ^ 2)) * h z ^ 2)
        (Icc z_o z_i) :=
      (((hg_cont.div (continuousOn_const.mul huStar_cont.sqrt) fun z hz =>
          mul_ne_zero two_ne_zero (hsu_ne z hz)).mul (hh'_cont.pow 2)).sub
        (((hU'_cont.div (continuousOn_const.mul (huStar_cont.sqrt.mul huStar_cont)) fun z hz =>
          mul_ne_zero (by norm_num) (mul_ne_zero (hsu_ne z hz) (huStar_ne z hz))).mul hh_cont).mul
          hh'_cont)).add
        ((((continuousOn_const.mul hg_cont).mul (hU'_cont.pow 2)).div
          (continuousOn_const.mul (huStar_cont.sqrt.mul (huStar_cont.pow 2))) fun z hz =>
          mul_ne_zero (by norm_num) (mul_ne_zero (hsu_ne z hz) (pow_ne_zero 2 (huStar_ne z hz)))).mul
          (hh_cont.pow 2))
    exact hc.intervalIntegrable_of_Icc hzi.le
  have hint_le := intervalIntegral.integral_mono_on hzi.le iL iR hpt
  rw [intervalIntegral.integral_const_mul] at hint_le
  have hCc_int : CcRound κP v z_o z_i = ∫ z in z_o..z_i, (κP z) ^ 2 * (v z) ^ 2 := rfl
  rw [← hCc_int] at hint_le
  unfold CcElec
  have hpref_nn : 0 ≤ Real.sqrt (relPotential eps Uo) / lorentzFactor eps Uo := by positivity
  have h1 := mul_le_mul_of_nonneg_left hint_le hpref_nn
  have h2 := mul_le_mul_of_nonneg_left hCc_v (mul_nonneg hpref_nn (mul_nonneg hCmin_nn hsuo_pos.le))
  have hlhs_eq :
      (relPotential eps Uo / lorentzFactor eps Uo) * Cmin * (1 / kEmax) *
        (Real.pi / 4 + (Real.pi / 4) *
          (Real.sqrt (relPotential eps Ui) * |h' z_i| / Real.sqrt (relPotential eps Uo)) ^ 2 *
          Real.sqrt (relPotential eps Uo / relPotential eps Ui)) =
      (Real.sqrt (relPotential eps Uo) / lorentzFactor eps Uo) *
        (Cmin * Real.sqrt (relPotential eps Uo)) *
        (Real.pi / (4 * kEmax) * (1 + |v' z_i| ^ 2)) := by
    rw [hv'_zi_sq]
    have hsqo : Real.sqrt (relPotential eps Uo) ^ 2 = relPotential eps Uo := Real.sq_sqrt huo_pos.le
    field_simp [hgo_pos.ne', hkEmax_pos.ne', hsuo_pos.ne']
    nlinarith [hsqo]
  linarith

/-- Theorem 3.2(ii), field-free object ramp bound:
when `U'(z_o) = 0`, `|U'(z)| ≤ E_br`, and `|U''(z)| ≤ (c_g / R) E_br`,
the Picht wavenumber obeys `√T_rel(z) ≤ rampEnvelope κ_{E,max} 0 c_g R z_o z`, yielding the
exact Bessel-`J_{1/4}` field-free endpoint enhancement `Φ_c(Λ_E)` in Eq. `eq:Cc_elec_floor`. -/
theorem law1E_field_free_picht_ramp
    {z_o z_i eps Umin Ebr cg R : ℝ}
    (heps : 0 ≤ eps) (hUmin : 0 < Umin) (hEbr : 0 < Ebr) (hcg : 0 < cg) (hR : 0 < R)
    {U U' U'' : ℝ → ℝ}
    (hU_lo : ∀ z ∈ Icc z_o z_i, Umin ≤ U z)
    (hdU' : ∀ z ∈ Icc z_o z_i, HasDerivAt U' (U'' z) z)
    (hU'_zo : U' z_o = 0)
    (hE_wall : ∀ z ∈ Icc z_o z_i, |U' z| ≤ Ebr)
    (hE'_wall : ∀ z ∈ Icc z_o z_i, |U'' z| ≤ cg * Ebr / R)
    {z : ℝ} (hz : z ∈ Icc z_o z_i) :
    Real.sqrt (pichtPotential eps (U z) (U' z)) ≤
      rampEnvelope (kappaEMax eps Umin Ebr) 0 cg R z_o z := by
  unfold rampEnvelope
  simp only [zero_mul, zero_add]
  have hU_z : 0 < U z := lt_of_lt_of_le hUmin (hU_lo z hz)
  have hmono := (law1E_relativistic_monotonicity heps hUmin (hU_lo z hz)).1
  have hu_min_pos : 0 < relPotential eps Umin := by
    unfold relPotential; exact mul_pos hUmin (by nlinarith)
  have hcoef : Real.sqrt (((lorentzFactor eps (U z)) ^ 2 + 2) / (16 * (relPotential eps (U z)) ^ 2)) ≤
      Real.sqrt ((lorentzFactor eps Umin) ^ 2 + 2) / (4 * relPotential eps Umin) := by
    have h1 : ((lorentzFactor eps (U z)) ^ 2 + 2) / (16 * (relPotential eps (U z)) ^ 2) ≤
        ((lorentzFactor eps Umin) ^ 2 + 2) / (16 * (relPotential eps Umin) ^ 2) := by
      have : ∀ a b : ℝ, a / (16 * b) = (1 / 16) * (a / b) := fun a b => by ring
      rw [this, this]
      exact mul_le_mul_of_nonneg_left hmono (by norm_num)
    refine le_trans (Real.sqrt_le_sqrt h1) ?_
    rw [Real.sqrt_div (by positivity),
        show 16 * (relPotential eps Umin) ^ 2 = (4 * relPotential eps Umin) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
  have hsqrt_picht : Real.sqrt (pichtPotential eps (U z) (U' z)) =
      Real.sqrt (((lorentzFactor eps (U z)) ^ 2 + 2) / (16 * (relPotential eps (U z)) ^ 2)) *
        |U' z| := by
    unfold pichtPotential
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]
  rw [hsqrt_picht]
  have hU'_ramp : |U' z| ≤ (cg * Ebr / R) * (z - z_o) := by
    have hconv : Convex ℝ (Icc z_o z_i) := convex_Icc z_o z_i
    have hbound := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hdU' t ht).hasDerivWithinAt)
      (fun t ht => by simpa [Real.norm_eq_abs] using hE'_wall t ht)
      (left_mem_Icc.mpr (le_trans hz.1 hz.2)) hz
    rw [hU'_zo, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hz.1)] at hbound
    exact hbound
  refine le_min ?_ ?_
  · unfold kappaEMax
    exact mul_le_mul hcoef (hE_wall z hz) (abs_nonneg _) (by positivity)
  · unfold kappaEMax
    have hmul := mul_le_mul hcoef hU'_ramp (abs_nonneg _) (by positivity)
    refine le_trans hmul ?_
    apply le_of_eq
    ring

/-- Theorem 3.2(ii), non-relativistic limit (`ε = 0`, `γ = 1`):
simplifies the base prefactor of Eq. `eq:Cc_elec_floor` to
`(5 π / (6 √3)) (U_o U_min / (U_max E_br)) (1 + |M|⁻² √(U_o / U_i))`. -/
theorem law1E_nonrelativistic_prefactor
    {Uo Ui Umin Umax Ebr M_inv : ℝ}
    (hUo : 0 < Uo) (_hUi : 0 < Ui) (hUmin : 0 < Umin) (hUmax : 0 < Umax) (hEbr : 0 < Ebr) :
    (relPotential 0 Uo / lorentzFactor 0 Uo) *
      ((6 * (lorentzFactor 0 Umax) ^ 2 - 1) /
        (2 * lorentzFactor 0 Umax * ((lorentzFactor 0 Umax) ^ 2 + 2) * relPotential 0 Umax)) *
      (1 / kappaEMax 0 Umin Ebr) *
      (Real.pi / 4 + (Real.pi / 4) * M_inv ^ 2 *
        Real.sqrt (relPotential 0 Uo / relPotential 0 Ui)) =
    (5 * Real.pi / (6 * Real.sqrt 3)) * (Uo * Umin / (Umax * Ebr)) *
      (1 + M_inv ^ 2 * Real.sqrt (Uo / Ui)) := by
  unfold kappaEMax relPotential lorentzFactor
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  simp only [zero_mul, add_zero, mul_one]
  norm_num
  field_simp [hUo.ne', hUmin.ne', hUmax.ne', hEbr.ne', h3.ne']

end ChargedParticleOptics
