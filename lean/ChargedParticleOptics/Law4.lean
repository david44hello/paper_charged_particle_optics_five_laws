-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ChargedParticleOptics.Defs

/-!
# Law 4: 3D Multipole C_s-Corrector Flux-Quantum, Chromatic, and Hexapole Crossover Laws

Formalizes both parts of Theorem 6.1 (`thm:law4`):
- Part (i): Octupole azimuthal average `(1/(2π)) ∫_0^{2π} (u_+ e^{iφ} + u_- e^{-iφ})⁴ dφ = 6 u_+² u_-²`,
  anisotropy identity `‖u_+ u_-‖² = (1/16) (λ₁ - λ₂)²` and round-beam null correction,
  (a) local magnetic-flux-quantum ceiling `|ΔC_s^{oct}| α_max⁴ ≤ (3/8) e B_sat R_c L_c / p₀`
      and `ΔW₄ / λ_dB ≤ (3/64) (B_sat R_c L_c) / Φ_{flux,0}` (Eq. `eq:flux_quantum`),
  (b) global chromatic–octupole penalty combining sharp Sobolev and `L^∞` bounds
      (Eq. `eq:chrom_oct`)
- Part (ii): Idealized 4f-telecentric double-hexapole `|z - s|` kernel folding,
  real-valuedness of `Q[k₃]`, exact double integral `∫∫ |z - s| = L_h³ / 3`,
  rigidity-squared ceiling `|ΔC_s^{hex}| ≤ (2/3)(e B_sat / (p₀ R_c²))² L_h³ h₀⁴` and
  bore-radius-independent `|ΔC_s^{hex}| α_max⁴ ≤ (2/3)(e B_sat / p₀)² L_h³` (Eq. `eq:hex_ceiling`),
  exact equality characterization, and octupole-vs-hexapole relativistic crossover rigidity
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Matrix

namespace ChargedParticleOptics

private lemma integral_exp_int_mul_I (k : ℤ) (hk : k ≠ 0) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((k : ℂ) * Complex.I * (φ : ℂ)) = 0 := by
  have hkC : (k : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
  have hF : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ => Complex.exp ((k : ℂ) * Complex.I * (t : ℂ)) / ((k : ℂ) * Complex.I))
        (Complex.exp ((k : ℂ) * Complex.I * (φ : ℂ))) φ := by
    intro φ _
    have hlin : HasDerivAt (fun t : ℝ => (k : ℂ) * Complex.I * (t : ℂ)) ((k : ℂ) * Complex.I) φ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul ((k : ℂ) * Complex.I)
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp ((k : ℂ) * Complex.I * (t : ℂ)))
        (Complex.exp ((k : ℂ) * Complex.I * (φ : ℂ)) * ((k : ℂ) * Complex.I)) φ :=
      hlin.cexp
    have hdiv := hexp.div_const ((k : ℂ) * Complex.I)
    rwa [mul_div_cancel_right₀ _ hkC] at hdiv
  have hc : Continuous (fun φ : ℝ => Complex.exp ((k : ℂ) * Complex.I * (φ : ℂ))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable 0 (2 * Real.pi))]
  have h2pi : Complex.exp ((k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    have harg : (k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [h2pi]
  simp

/-- Theorem 6.1(i), Step 1: Azimuthal average of `(u_+ e^{iφ} + u_- e^{-iφ})⁴` over `[0, 2π]`
equals `6 u_+² u_-²`. -/
theorem law4_octupole_azimuthal_average (u_p u_m : ℂ) :
    (1 / (2 * Real.pi : ℂ)) *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (u_p * Complex.exp (Complex.I * φ) + u_m * Complex.exp (-(Complex.I * φ))) ^ 4 =
      6 * u_p ^ 2 * u_m ^ 2 := by
  have hexpand : ∀ φ : ℝ,
      (u_p * Complex.exp (Complex.I * (φ : ℂ)) + u_m * Complex.exp (-(Complex.I * (φ : ℂ)))) ^ 4 =
      u_p ^ 4 * Complex.exp ((4 : ℤ) * Complex.I * (φ : ℂ)) +
      (4 * u_p ^ 3 * u_m) * Complex.exp ((2 : ℤ) * Complex.I * (φ : ℂ)) +
      (6 * u_p ^ 2 * u_m ^ 2) +
      (4 * u_p * u_m ^ 3) * Complex.exp ((-2 : ℤ) * Complex.I * (φ : ℂ)) +
      u_m ^ 4 * Complex.exp ((-4 : ℤ) * Complex.I * (φ : ℂ)) := by
    intro φ
    have h1 : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ))) = 1 := by
      rw [← Complex.exp_add]; simp
    have h2 : Complex.exp (Complex.I * (φ : ℂ)) ^ 2 =
        Complex.exp ((2 : ℤ) * Complex.I * (φ : ℂ)) := by
      rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
    have h4 : Complex.exp (Complex.I * (φ : ℂ)) ^ 4 =
        Complex.exp ((4 : ℤ) * Complex.I * (φ : ℂ)) := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2, sq, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hm2 : Complex.exp (-(Complex.I * (φ : ℂ))) ^ 2 =
        Complex.exp ((-2 : ℤ) * Complex.I * (φ : ℂ)) := by
      rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
    have hm4 : Complex.exp (-(Complex.I * (φ : ℂ))) ^ 4 =
        Complex.exp ((-4 : ℤ) * Complex.I * (φ : ℂ)) := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hm2, sq, ← Complex.exp_add]
      congr 1; push_cast; ring
    have h31 : Complex.exp (Complex.I * (φ : ℂ)) ^ 3 * Complex.exp (-(Complex.I * (φ : ℂ))) =
        Complex.exp ((2 : ℤ) * Complex.I * (φ : ℂ)) := by
      calc Complex.exp (Complex.I * (φ : ℂ)) ^ 3 * Complex.exp (-(Complex.I * (φ : ℂ)))
          = Complex.exp (Complex.I * (φ : ℂ)) ^ 2 *
              (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ)))) := by ring
        _ = Complex.exp ((2 : ℤ) * Complex.I * (φ : ℂ)) := by rw [h1, mul_one, h2]
    have h13 : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ))) ^ 3 =
        Complex.exp ((-2 : ℤ) * Complex.I * (φ : ℂ)) := by
      calc Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ))) ^ 3
          = (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ)))) *
              Complex.exp (-(Complex.I * (φ : ℂ))) ^ 2 := by ring
        _ = Complex.exp ((-2 : ℤ) * Complex.I * (φ : ℂ)) := by rw [h1, one_mul, hm2]
    have h22 : Complex.exp (Complex.I * (φ : ℂ)) ^ 2 * Complex.exp (-(Complex.I * (φ : ℂ))) ^ 2 = 1 := by
      rw [← mul_pow, h1, one_pow]
    calc (u_p * Complex.exp (Complex.I * (φ : ℂ)) + u_m * Complex.exp (-(Complex.I * (φ : ℂ)))) ^ 4
        = u_p ^ 4 * Complex.exp (Complex.I * (φ : ℂ)) ^ 4 +
          4 * u_p ^ 3 * u_m * (Complex.exp (Complex.I * (φ : ℂ)) ^ 3 * Complex.exp (-(Complex.I * (φ : ℂ)))) +
          6 * u_p ^ 2 * u_m ^ 2 * (Complex.exp (Complex.I * (φ : ℂ)) ^ 2 * Complex.exp (-(Complex.I * (φ : ℂ))) ^ 2) +
          4 * u_p * u_m ^ 3 * (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ))) ^ 3) +
          u_m ^ 4 * Complex.exp (-(Complex.I * (φ : ℂ))) ^ 4 := by ring
      _ = _ := by rw [h4, h31, h22, h13, hm4]; ring
  simp_rw [hexpand]
  have hint : ∀ k : ℤ, IntervalIntegrable
      (fun φ : ℝ => Complex.exp ((k : ℂ) * Complex.I * (φ : ℂ))) volume 0 (2 * Real.pi) :=
    fun k => (by fun_prop : Continuous fun φ : ℝ =>
      Complex.exp ((k : ℂ) * Complex.I * (φ : ℂ))).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_add
      ((((hint 4).const_mul _).add ((hint 2).const_mul _)).add intervalIntegrable_const |>.add
        ((hint (-2)).const_mul _)) ((hint (-4)).const_mul _),
      intervalIntegral.integral_add
      ((((hint 4).const_mul _).add ((hint 2).const_mul _)).add intervalIntegrable_const)
      ((hint (-2)).const_mul _),
      intervalIntegral.integral_add
      (((hint 4).const_mul _).add ((hint 2).const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_add ((hint 4).const_mul _) ((hint 2).const_mul _)]
  simp only [intervalIntegral.integral_const_mul,
    integral_exp_int_mul_I 4 (by norm_num),
    integral_exp_int_mul_I 2 (by norm_num),
    integral_exp_int_mul_I (-2) (by norm_num),
    integral_exp_int_mul_I (-4) (by norm_num),
    intervalIntegral.integral_const, Complex.real_smul, mul_zero, zero_add, add_zero, sub_zero]
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  push_cast
  field_simp [h2pi_ne]

/-- Theorem 6.1(i), Eq. `eq:oct_Cs`: Anisotropy identity
`‖u_+ u_-‖² = (1/16) (λ₁ - λ₂)²` from `‖u_+‖² + ‖u_-‖² = (λ₁ + λ₂)/2` and
`(‖u_+‖² - ‖u_-‖²)² = λ₁ λ₂`. In particular, a round beam (`λ₁ = λ₂`) has `u_+ u_- = 0`. -/
theorem law4_octupole_anisotropy_identity
    {u_p u_m : ℂ} {lam1 lam2 : ℝ}
    (hsum : ‖u_p‖ ^ 2 + ‖u_m‖ ^ 2 = (lam1 + lam2) / 2)
    (hdiff : (‖u_p‖ ^ 2 - ‖u_m‖ ^ 2) ^ 2 = lam1 * lam2) :
    ‖u_p * u_m‖ ^ 2 = (1 / 16 : ℝ) * (lam1 - lam2) ^ 2 := by
  have h1 : 4 * ‖u_p‖ ^ 2 * ‖u_m‖ ^ 2 =
      (‖u_p‖ ^ 2 + ‖u_m‖ ^ 2) ^ 2 - (‖u_p‖ ^ 2 - ‖u_m‖ ^ 2) ^ 2 := by ring
  rw [norm_mul, mul_pow]
  nlinarith

/-- Theorem 6.1(i)(a), Eq. `eq:flux_quantum`: Local magnetic-flux-quantum ceiling (independent of `L`). -/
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
    (deltaW4 dCs αmax / lamdB ≤ (3 / 64 : ℝ) * (Bsat * Rc * Lc / fluxQuantum h e)) := by
  dsimp only
  have hsum_le : ∀ z ∈ Icc a b, ‖u_p z‖ + ‖u_m z‖ ≤ Rc / αmax := by
    intro z hz
    set θ1 := (u_p z).arg
    set θ2 := (u_m z).arg
    set φ := (θ2 - θ1) / 2
    have hcl := hclear z hz φ
    have hup : u_p z * Complex.exp (Complex.I * (φ : ℂ)) =
        (‖u_p z‖ : ℂ) * Complex.exp (((θ1 + θ2) / 2 : ℝ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (u_p z)]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; simp only [θ1, θ2, φ]; push_cast; ring
    have hum : u_m z * Complex.exp (-(Complex.I * (φ : ℂ))) =
        (‖u_m z‖ : ℂ) * Complex.exp (((θ1 + θ2) / 2 : ℝ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (u_m z)]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; simp only [θ1, θ2, φ]; push_cast; ring
    rw [hup, hum, ← add_mul, ← Complex.ofReal_add, norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hα,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hcl
    exact (le_div_iff₀' hα).mpr hcl
  have hpt : ∀ z ∈ Icc a b,
      |(o z * (u_p z) ^ 2 * (u_m z) ^ 2).im| ≤ Bsat * Rc / (16 * αmax ^ 4) := by
    intro z hz
    have h1 : |(o z * (u_p z) ^ 2 * (u_m z) ^ 2).im| ≤ ‖o z * (u_p z) ^ 2 * (u_m z) ^ 2‖ :=
      Complex.abs_im_le_norm _
    have h2 : ‖o z * (u_p z) ^ 2 * (u_m z) ^ 2‖ = ‖o z‖ * (‖u_p z‖ * ‖u_m z‖) ^ 2 := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow]; ring
    have hamgm : ‖u_p z‖ * ‖u_m z‖ ≤ (Rc / (2 * αmax)) ^ 2 := by
      have hs := hsum_le z hz
      have hsq : 4 * (‖u_p z‖ * ‖u_m z‖) ≤ (‖u_p z‖ + ‖u_m z‖) ^ 2 := by
        nlinarith [sq_nonneg (‖u_p z‖ - ‖u_m z‖)]
      have hsq2 : (‖u_p z‖ + ‖u_m z‖) ^ 2 ≤ (Rc / αmax) ^ 2 :=
        pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) hs 2
      have h4 : (Rc / (2 * αmax)) ^ 2 = (Rc / αmax) ^ 2 / 4 := by ring
      linarith
    have hprod2 : (‖u_p z‖ * ‖u_m z‖) ^ 2 ≤ Rc ^ 4 / (16 * αmax ^ 4) := by
      have hsq := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hamgm 2
      refine le_trans hsq (le_of_eq ?_); ring
    have ho := ho_bound z hz
    refine le_trans h1 ?_
    rw [h2]
    refine le_trans (mul_le_mul ho hprod2 (sq_nonneg _) (by positivity)) (le_of_eq ?_)
    field_simp [hRc.ne', hα.ne']
  have hint_bound : |∫ z in a..b, (o z * (u_p z) ^ 2 * (u_m z) ^ 2).im| ≤
      (Bsat * Rc / (16 * αmax ^ 4)) * (b - a) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := Bsat * Rc / (16 * αmax ^ 4))
      (f := fun z => (o z * (u_p z) ^ 2 * (u_m z) ^ 2).im)
      (fun z hz => by
        rw [Set.uIoc_of_le hab] at hz
        simpa [Real.norm_eq_abs] using hpt z ⟨hz.1.le, hz.2⟩)
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using h
  have hdCs_bound : |deltaCsOct q p0 o u_p u_m a b| * αmax ^ 4 ≤
      (3 / 8 : ℝ) * (e * Bsat * Rc * (b - a) / p0) := by
    unfold deltaCsOct
    rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), hq,
        abs_of_pos hp0]
    have hmul := mul_le_mul_of_nonneg_left hint_bound (by positivity : 0 ≤ 6 * e / p0)
    have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ αmax ^ 4)
    refine le_trans hmul2 (le_of_eq ?_)
    field_simp [hp0.ne', hα.ne']
    ring
  refine ⟨hdCs_bound, ?_⟩
  unfold deltaW4 fluxQuantum
  have h1 := mul_le_mul_of_nonneg_left hdCs_bound (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have h2 := div_le_div_of_nonneg_right h1 hlam.le
  refine le_trans (le_of_eq ?_) (le_trans h2 (le_of_eq ?_))
  · ring
  · rw [← hdeBroglie]
    field_simp [he.ne', hp0.ne', hlam.ne']
    ring

private lemma scalar_linfty_bound_dirichlet
    {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf : ∀ z ∈ Icc a b, HasDerivAt f (f' z) z)
    (hf'_cont : ContinuousOn f' (Icc a b))
    (hfa : f a = 0) (hfb : f b = 0) :
    ∀ z ∈ Icc a b, (f z) ^ 2 ≤ ((b - a) / 4) * ∫ t in a..b, (f' t) ^ 2 := by
  have hcs : ∀ u v : ℝ, u ≤ v → ContinuousOn f' (Icc u v) →
      (∫ t in u..v, f' t) ^ 2 ≤ (v - u) * ∫ t in u..v, (f' t) ^ 2 := by
    intro u v huv hfc
    have hint1 : IntervalIntegrable f' volume u v := hfc.intervalIntegrable_of_Icc huv
    have hint2 : IntervalIntegrable (fun t => (f' t) ^ 2) volume u v :=
      (hfc.pow 2).intervalIntegrable_of_Icc huv
    by_cases heq : u = v
    · subst heq; simp
    · have hlt : u < v := lt_of_le_of_ne huv heq
      set c := (∫ t in u..v, f' t) / (v - u)
      have hnn : 0 ≤ ∫ t in u..v, (f' t - c) ^ 2 :=
        intervalIntegral.integral_nonneg huv fun t _ => sq_nonneg _
      have hexp : ∀ t : ℝ, (f' t - c) ^ 2 = (f' t) ^ 2 - 2 * c * f' t + c ^ 2 := fun t => by ring
      simp_rw [hexp] at hnn
      rw [intervalIntegral.integral_add (hint2.sub (hint1.const_mul (2 * c))) intervalIntegrable_const,
          intervalIntegral.integral_sub hint2 (hint1.const_mul (2 * c)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hnn
      have hsub_pos : 0 < v - u := sub_pos.mpr hlt
      have hc_eq : c * (v - u) = ∫ t in u..v, f' t := div_mul_cancel₀ _ hsub_pos.ne'
      have hsimpl : (∫ t in u..v, (f' t) ^ 2) - 2 * c * (∫ t in u..v, f' t) + (v - u) * c ^ 2 =
          (∫ t in u..v, (f' t) ^ 2) - (∫ t in u..v, f' t) ^ 2 / (v - u) := by
        simp only [c]; field_simp [hsub_pos.ne']; ring
      rw [hsimpl] at hnn
      have := (div_le_iff₀ hsub_pos).mp (sub_nonneg.mp hnn)
      linarith
  intro z hz
  have hint_sq : IntervalIntegrable (fun t => (f' t) ^ 2) volume a b :=
    (hf'_cont.pow 2).intervalIntegrable_of_Icc hab.le
  have hint_left : IntervalIntegrable (fun t => (f' t) ^ 2) volume a z :=
    ((hf'_cont.mono (Icc_subset_Icc_right hz.2)).pow 2).intervalIntegrable_of_Icc hz.1
  have hint_right : IntervalIntegrable (fun t => (f' t) ^ 2) volume z b :=
    ((hf'_cont.mono (Icc_subset_Icc_left hz.1)).pow 2).intervalIntegrable_of_Icc hz.2
  have hL : (f z) ^ 2 ≤ (z - a) * ∫ t in a..z, (f' t) ^ 2 := by
    have hftc : ∫ t in a..z, f' t = f z - f a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hf t (by rw [Set.uIcc_of_le hz.1] at ht; exact ⟨ht.1, le_trans ht.2 hz.2⟩))
        ((hf'_cont.mono (Icc_subset_Icc_right hz.2)).intervalIntegrable_of_Icc hz.1)
    rw [hfa, sub_zero] at hftc
    rw [← hftc]
    exact hcs a z hz.1 (hf'_cont.mono (Icc_subset_Icc_right hz.2))
  have hR : (f z) ^ 2 ≤ (b - z) * ∫ t in z..b, (f' t) ^ 2 := by
    have hftc : ∫ t in z..b, f' t = f b - f z :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hf t (by rw [Set.uIcc_of_le hz.2] at ht; exact ⟨le_trans hz.1 ht.1, ht.2⟩))
        ((hf'_cont.mono (Icc_subset_Icc_left hz.1)).intervalIntegrable_of_Icc hz.2)
    rw [hfb, zero_sub] at hftc
    have hsq : (f z) ^ 2 = (∫ t in z..b, f' t) ^ 2 := by rw [hftc]; ring
    rw [hsq]
    exact hcs z b hz.2 (hf'_cont.mono (Icc_subset_Icc_left hz.1))
  have hsplit : (∫ t in a..z, (f' t) ^ 2) + (∫ t in z..b, (f' t) ^ 2) = ∫ t in a..b, (f' t) ^ 2 :=
    intervalIntegral.integral_add_adjacent_intervals hint_left hint_right
  have hprod : (z - a) * (b - z) ≤ (b - a) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((z - a) - (b - z))]
  have hcomb : (b - a) * (f z) ^ 2 ≤ (z - a) * (b - z) * ∫ t in a..b, (f' t) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hz.2)
    have h2 := mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hz.1)
    nlinarith [hsplit]
  have hint_nn : 0 ≤ ∫ t in a..b, (f' t) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun t _ => sq_nonneg _
  have hcomb2 : (b - a) * (f z) ^ 2 ≤ (b - a) ^ 2 / 4 * ∫ t in a..b, (f' t) ^ 2 :=
    le_trans hcomb (mul_le_mul_of_nonneg_right hprod hint_nn)
  have hba : 0 < b - a := sub_pos.mpr hab
  nlinarith

/-- Theorem 6.1(i)(b), Eq. `eq:chrom_oct`: Global chromatic–octupole penalty for any purely
magnetic straight-axis stigmatic column (`X(z_o) = X(z_i) = 0`) with `I_c = [a, b] ⊆ [z_o, z_i]`,
with complex normal modes `u_±` defined directly from the `2 × 2` axial-ray matrix `X`. -/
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
        (e * Bsat / (p0 * Rc ^ 3)) * trCc ^ 2 := by
  dsimp only
  set u_p : ℝ → ℂ := fun z =>
    (((X z 0 0 + X z 1 1 : ℝ) : ℂ) + Complex.I * ((X z 1 0 - X z 0 1 : ℝ) : ℂ)) / 2
  set u_m : ℝ → ℂ := fun z =>
    (((X z 0 0 - X z 1 1 : ℝ) : ℂ) + Complex.I * ((X z 1 0 + X z 0 1 : ℝ) : ℂ)) / 2
  have hupm_frob : ∀ z ∈ Icc a b, ‖u_p z * u_m z‖ ^ 2 ≤ (1 / 16 : ℝ) * (Matrix.trace ((X z)ᵀ * X z)) ^ 2 := by
    intro z _
    have hnorm_p : ‖u_p z‖ ^ 2 = ((X z 0 0 + X z 1 1) ^ 2 + (X z 1 0 - X z 0 1) ^ 2) / 4 := by
      rw [Complex.sq_norm]
      simp only [u_p, Complex.normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hnorm_m : ‖u_m z‖ ^ 2 = ((X z 0 0 - X z 1 1) ^ 2 + (X z 1 0 + X z 0 1) ^ 2) / 4 := by
      rw [Complex.sq_norm]
      simp only [u_m, Complex.normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have htr : Matrix.trace ((X z)ᵀ * X z) =
        (X z 0 0) ^ 2 + (X z 1 0) ^ 2 + (X z 0 1) ^ 2 + (X z 1 1) ^ 2 := by
      simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hsum : ‖u_p z‖ ^ 2 + ‖u_m z‖ ^ 2 = (1 / 2 : ℝ) * Matrix.trace ((X z)ᵀ * X z) := by
      rw [hnorm_p, hnorm_m, htr]; ring
    rw [norm_mul, mul_pow]
    nlinarith [sq_nonneg (‖u_p z‖ ^ 2 - ‖u_m z‖ ^ 2)]
  have hX_cont : ∀ i j, ContinuousOn (fun z => X z i j) (Icc z_o z_i) := fun i j z hz =>
    (hX z hz i j).continuousAt.continuousWithinAt
  have htrX_cont : ContinuousOn (fun z => Matrix.trace ((X z)ᵀ * X z)) (Icc z_o z_i) := by
    have heq : (fun z => Matrix.trace ((X z)ᵀ * X z)) =
        fun z => (((X z 0 0) ^ 2 + (X z 1 0) ^ 2) + (X z 0 1) ^ 2) + (X z 1 1) ^ 2 := by
      funext z; simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [heq]
    exact ((((hX_cont 0 0).pow 2).add ((hX_cont 1 0).pow 2)).add ((hX_cont 0 1).pow 2)).add
      ((hX_cont 1 1).pow 2)
  have htrX'_eq : (fun z => Matrix.trace ((X' z)ᵀ * X' z)) =
      fun z => (X' z 0 0) ^ 2 + (X' z 1 0) ^ 2 + (X' z 0 1) ^ 2 + (X' z 1 1) ^ 2 := by
    funext z; simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have htrCc_eq : ∫ z in z_o..z_i, Matrix.trace ((X' z)ᵀ * X' z) =
      2 * Matrix.trace (CcMagMatrix X' z_o z_i) := by
    unfold CcMagMatrix matIntegral
    simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Fin.sum_univ_two]
    have h00 : IntervalIntegrable (fun z => ((X' z)ᵀ * X' z) 0 0) volume z_o z_i := by
      have : (fun z => ((X' z)ᵀ * X' z) 0 0) = fun z => (X' z 0 0) ^ 2 + (X' z 1 0) ^ 2 := by
        funext z; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
      rw [this]; exact (((hX'_cont 0 0).pow 2).add ((hX'_cont 1 0).pow 2)).intervalIntegrable_of_Icc hzi.le
    have h11 : IntervalIntegrable (fun z => ((X' z)ᵀ * X' z) 1 1) volume z_o z_i := by
      have : (fun z => ((X' z)ᵀ * X' z) 1 1) = fun z => (X' z 0 1) ^ 2 + (X' z 1 1) ^ 2 := by
        funext z; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
      rw [this]; exact (((hX'_cont 0 1).pow 2).add ((hX'_cont 1 1).pow 2)).intervalIntegrable_of_Icc hzi.le
    rw [intervalIntegral.integral_add h00 h11]
    ring
  have hbase : |deltaCsOct q p0 o u_p u_m a b| ≤
      (3 / 8 : ℝ) * (e * Bsat / (p0 * Rc ^ 3)) *
        ∫ z in a..b, (Matrix.trace ((X z)ᵀ * X z)) ^ 2 := by
    unfold deltaCsOct
    rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), hq,
        abs_of_pos hp0]
    have hint_le : |∫ z in a..b, (o z * (u_p z) ^ 2 * (u_m z) ^ 2).im| ≤
        ∫ z in a..b, (Bsat / (16 * Rc ^ 3)) * (Matrix.trace ((X z)ᵀ * X z)) ^ 2 := by
      refine le_trans (intervalIntegral.abs_integral_le_integral_abs hab) ?_
      refine intervalIntegral.integral_mono_on hab hint.abs
        (((htrX_cont.mono (Icc_subset_Icc hza hbz)).pow 2).const_mul _ |>.intervalIntegrable_of_Icc hab)
        fun z hz => ?_
      have h1 : |(o z * (u_p z) ^ 2 * (u_m z) ^ 2).im| ≤ ‖o z * (u_p z) ^ 2 * (u_m z) ^ 2‖ :=
        Complex.abs_im_le_norm _
      have h2 : ‖o z * (u_p z) ^ 2 * (u_m z) ^ 2‖ = ‖o z‖ * ‖u_p z * u_m z‖ ^ 2 := by
        rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]; ring
      refine le_trans h1 ?_
      rw [h2]
      refine le_trans (mul_le_mul (ho_bound z hz) (hupm_frob z hz) (sq_nonneg _) (by positivity))
        (le_of_eq ?_)
      ring
    rw [intervalIntegral.integral_const_mul] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ 6 * e / p0)
    refine le_trans hmul (le_of_eq ?_)
    ring
  have htrCc_nn : 0 ≤ Matrix.trace (CcMagMatrix X' z_o z_i) := by
    have hnn : 0 ≤ ∫ z in z_o..z_i, Matrix.trace ((X' z)ᵀ * X' z) := by
      rw [htrX'_eq]
      exact intervalIntegral.integral_nonneg hzi.le fun z _ => by positivity
    linarith
  have hbound_sob : ∫ z in a..b, (Matrix.trace ((X z)ᵀ * X z)) ^ 2 ≤
      4 * CSob4 K0 * (z_i - z_o) ^ 3 * (Matrix.trace (CcMagMatrix X' z_o z_i)) ^ 2 := by
    have hsub1 : ∫ z in a..b, (Matrix.trace ((X z)ᵀ * X z)) ^ 2 ≤
        ∫ z in z_o..z_i, (Matrix.trace ((X z)ᵀ * X z)) ^ 2 := by
      have hint_za : IntervalIntegrable (fun z => (Matrix.trace ((X z)ᵀ * X z)) ^ 2) volume z_o a :=
        ((htrX_cont.mono (Icc_subset_Icc_right (le_trans hab hbz))).pow 2).intervalIntegrable_of_Icc hza
      have hint_ab : IntervalIntegrable (fun z => (Matrix.trace ((X z)ᵀ * X z)) ^ 2) volume a b :=
        ((htrX_cont.mono (Icc_subset_Icc hza hbz)).pow 2).intervalIntegrable_of_Icc hab
      have hint_bz : IntervalIntegrable (fun z => (Matrix.trace ((X z)ᵀ * X z)) ^ 2) volume b z_i :=
        ((htrX_cont.mono (Icc_subset_Icc_left (le_trans hza hab))).pow 2).intervalIntegrable_of_Icc hbz
      have h1 : 0 ≤ ∫ z in z_o..a, (Matrix.trace ((X z)ᵀ * X z)) ^ 2 :=
        intervalIntegral.integral_nonneg hza fun _ _ => sq_nonneg _
      have h2 : 0 ≤ ∫ z in b..z_i, (Matrix.trace ((X z)ᵀ * X z)) ^ 2 :=
        intervalIntegral.integral_nonneg hbz fun _ _ => sq_nonneg _
      have hadd := intervalIntegral.integral_add_adjacent_intervals hint_za hint_ab
      have hadd2 := intervalIntegral.integral_add_adjacent_intervals (hint_za.trans hint_ab) hint_bz
      linarith
    refine le_trans hsub1 (le_trans hSob (le_of_eq ?_))
    rw [htrCc_eq]; ring
  have hbound_linf : ∫ z in a..b, (Matrix.trace ((X z)ᵀ * X z)) ^ 2 ≤
      (b - a) * (z_i - z_o) ^ 2 / 4 * (Matrix.trace (CcMagMatrix X' z_o z_i)) ^ 2 := by
    have hpt_frob : ∀ z ∈ Icc z_o z_i,
        Matrix.trace ((X z)ᵀ * X z) ≤ ((z_i - z_o) / 2) * Matrix.trace (CcMagMatrix X' z_o z_i) := by
      intro z hz
      have h00 := scalar_linfty_bound_dirichlet hzi (fun t ht => hX t ht 0 0) (hX'_cont 0 0)
        (by rw [hXzo]; rfl) (by rw [hXzi]; rfl) z hz
      have h10 := scalar_linfty_bound_dirichlet hzi (fun t ht => hX t ht 1 0) (hX'_cont 1 0)
        (by rw [hXzo]; rfl) (by rw [hXzi]; rfl) z hz
      have h01 := scalar_linfty_bound_dirichlet hzi (fun t ht => hX t ht 0 1) (hX'_cont 0 1)
        (by rw [hXzo]; rfl) (by rw [hXzi]; rfl) z hz
      have h11 := scalar_linfty_bound_dirichlet hzi (fun t ht => hX t ht 1 1) (hX'_cont 1 1)
        (by rw [hXzo]; rfl) (by rw [hXzi]; rfl) z hz
      have hlhs : Matrix.trace ((X z)ᵀ * X z) =
          (X z 0 0) ^ 2 + (X z 1 0) ^ 2 + (X z 0 1) ^ 2 + (X z 1 1) ^ 2 := by
        simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring
      have hsum_int :
          (∫ t in z_o..z_i, (X' t 0 0) ^ 2) + (∫ t in z_o..z_i, (X' t 1 0) ^ 2) +
          (∫ t in z_o..z_i, (X' t 0 1) ^ 2) + (∫ t in z_o..z_i, (X' t 1 1) ^ 2) =
          2 * Matrix.trace (CcMagMatrix X' z_o z_i) := by
        rw [← htrCc_eq, htrX'_eq]
        have i00 : IntervalIntegrable (fun t => (X' t 0 0) ^ 2) volume z_o z_i :=
          ((hX'_cont 0 0).pow 2).intervalIntegrable_of_Icc hzi.le
        have i10 : IntervalIntegrable (fun t => (X' t 1 0) ^ 2) volume z_o z_i :=
          ((hX'_cont 1 0).pow 2).intervalIntegrable_of_Icc hzi.le
        have i01 : IntervalIntegrable (fun t => (X' t 0 1) ^ 2) volume z_o z_i :=
          ((hX'_cont 0 1).pow 2).intervalIntegrable_of_Icc hzi.le
        have i11 : IntervalIntegrable (fun t => (X' t 1 1) ^ 2) volume z_o z_i :=
          ((hX'_cont 1 1).pow 2).intervalIntegrable_of_Icc hzi.le
        rw [intervalIntegral.integral_add ((i00.add i10).add i01) i11,
            intervalIntegral.integral_add (i00.add i10) i01,
            intervalIntegral.integral_add i00 i10]
      rw [hlhs]
      have hcomb : (z_i - z_o) / 4 *
          (((∫ t in z_o..z_i, (X' t 0 0) ^ 2) + (∫ t in z_o..z_i, (X' t 1 0) ^ 2) +
            (∫ t in z_o..z_i, (X' t 0 1) ^ 2) + (∫ t in z_o..z_i, (X' t 1 1) ^ 2))) =
          (z_i - z_o) / 2 * Matrix.trace (CcMagMatrix X' z_o z_i) := by
        rw [hsum_int]; ring
      linarith
    have hint_ab : IntervalIntegrable (fun z => (Matrix.trace ((X z)ᵀ * X z)) ^ 2) volume a b :=
      ((htrX_cont.mono (Icc_subset_Icc hza hbz)).pow 2).intervalIntegrable_of_Icc hab
    have hle := intervalIntegral.integral_mono_on hab hint_ab intervalIntegrable_const
      (fun z hz => by
        have hz' : z ∈ Icc z_o z_i := ⟨le_trans hza hz.1, le_trans hz.2 hbz⟩
        have htr_nn : 0 ≤ Matrix.trace ((X z)ᵀ * X z) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
            Fin.sum_univ_two]
          nlinarith [sq_nonneg (X z 0 0), sq_nonneg (X z 1 0), sq_nonneg (X z 0 1), sq_nonneg (X z 1 1)]
        exact pow_le_pow_left₀ htr_nn (hpt_frob z hz') 2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    refine le_trans hle (le_of_eq ?_)
    ring
  have hcoef_nn : 0 ≤ e * Bsat / (p0 * Rc ^ 3) := by positivity
  rw [min_mul_of_nonneg _ _ hcoef_nn, min_mul_of_nonneg _ _ (sq_nonneg _)]
  refine le_min ?_ ?_
  · refine le_trans hbase ?_
    refine le_trans (mul_le_mul_of_nonneg_left hbound_sob (by positivity)) (le_of_eq ?_)
    ring
  · refine le_trans hbase ?_
    refine le_trans (mul_le_mul_of_nonneg_left hbound_linf (by positivity)) (le_of_eq ?_)
    ring

private lemma abs_sub_inner_integral {Lh z : ℝ} (hLh : 0 ≤ Lh) (hz : z ∈ Icc 0 Lh) :
    ∫ s in (0 : ℝ)..Lh, |z - s| = z ^ 2 - Lh * z + Lh ^ 2 / 2 := by
  have hcont : Continuous (fun s : ℝ => |z - s|) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 z) (hcont.intervalIntegrable z Lh)]
  have hleft : ∫ s in (0 : ℝ)..z, |z - s| = z ^ 2 / 2 := by
    have heq : EqOn (fun s => |z - s|) (fun s => z - s) (Set.uIcc 0 z) := by
      intro s hs; rw [Set.uIcc_of_le hz.1] at hs; exact abs_of_nonneg (sub_nonneg.mpr hs.2)
    rw [intervalIntegral.integral_congr heq]
    have hF : ∀ s ∈ Set.uIcc (0 : ℝ) z, HasDerivAt (fun t => z * t - t ^ 2 / 2) (z - s) s := by
      intro s _
      have h' : HasDerivAt (fun t : ℝ => z * t - t ^ 2 / 2)
          (z * 1 - (2 : ℕ) * s ^ (2 - 1) / 2) s :=
        ((hasDerivAt_id s).const_mul z).sub ((hasDerivAt_pow 2 s).div_const 2)
      have hval : z * 1 - (2 : ℕ) * s ^ (2 - 1) / 2 = z - s := by push_cast; ring
      rwa [hval] at h'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((continuous_const.sub continuous_id).intervalIntegrable 0 z)]
    ring
  have hright : ∫ s in z..Lh, |z - s| = (Lh - z) ^ 2 / 2 := by
    have heq : EqOn (fun s => |z - s|) (fun s => s - z) (Set.uIcc z Lh) := by
      intro s hs; rw [Set.uIcc_of_le hz.2] at hs; dsimp only; rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr hs.1)
    rw [intervalIntegral.integral_congr heq]
    have hF : ∀ s ∈ Set.uIcc z Lh, HasDerivAt (fun t => t ^ 2 / 2 - z * t) (s - z) s := by
      intro s _
      have h' : HasDerivAt (fun t : ℝ => t ^ 2 / 2 - z * t)
          ((2 : ℕ) * s ^ (2 - 1) / 2 - z * 1) s :=
        ((hasDerivAt_pow 2 s).div_const 2).sub ((hasDerivAt_id s).const_mul z)
      have hval : (2 : ℕ) * s ^ (2 - 1) / 2 - z * 1 = s - z := by push_cast; ring
      rwa [hval] at h'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((continuous_id.sub continuous_const).intervalIntegrable z Lh)]
    ring
  rw [hleft, hright]; ring

private lemma abs_sub_double_integral (Lh : ℝ) (hLh : 0 ≤ Lh) :
    ∫ z in (0 : ℝ)..Lh, ∫ s in (0 : ℝ)..Lh, |z - s| = Lh ^ 3 / 3 := by
  have hinner : ∀ z ∈ Set.uIcc (0 : ℝ) Lh,
      ∫ s in (0 : ℝ)..Lh, |z - s| = z ^ 2 - Lh * z + Lh ^ 2 / 2 := by
    intro z hz; rw [Set.uIcc_of_le hLh] at hz; exact abs_sub_inner_integral hLh hz
  rw [intervalIntegral.integral_congr hinner]
  have hF : ∀ z ∈ Set.uIcc (0 : ℝ) Lh,
      HasDerivAt (fun t => t ^ 3 / 3 - Lh * t ^ 2 / 2 + Lh ^ 2 / 2 * t)
        (z ^ 2 - Lh * z + Lh ^ 2 / 2) z := by
    intro z _
    have h' : HasDerivAt (fun t : ℝ => t ^ 3 / 3 - Lh * t ^ 2 / 2 + Lh ^ 2 / 2 * t)
        ((3 : ℕ) * z ^ (3 - 1) / 3 - Lh * ((2 : ℕ) * z ^ (2 - 1)) / 2 + Lh ^ 2 / 2 * 1) z :=
      (((hasDerivAt_pow 3 z).div_const 3).sub (((hasDerivAt_pow 2 z).const_mul Lh).div_const 2)).add
        ((hasDerivAt_id z).const_mul (Lh ^ 2 / 2))
    have hval : (3 : ℕ) * z ^ (3 - 1) / 3 - Lh * ((2 : ℕ) * z ^ (2 - 1)) / 2 + Lh ^ 2 / 2 * 1 =
        z ^ 2 - Lh * z + Lh ^ 2 / 2 := by push_cast; ring
    rwa [hval] at h'
  have hc : Continuous (fun z : ℝ => z ^ 2 - Lh * z + Lh ^ 2 / 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable 0 Lh)]
  ring

/-- Theorem 6.1(ii), Step 3: Double-hexapole kernel folding `f₁(z) + f₂(z) = ∫_0^{L_h} |z - s| k₃(s) ds`
and real-valuedness of `Q[k₃]` (`(hexQuadForm k3 Lh).im = 0`). -/
theorem law4_hexapole_kernel_folding_and_real
    {Lh : ℝ} (hLh : 0 ≤ Lh) {k3 : ℝ → ℂ} (hk3_cont : ContinuousOn k3 (Icc 0 Lh)) :
    (∀ z ∈ Icc 0 Lh,
      (∫ s in (0 : ℝ)..z, ((z - s : ℝ) : ℂ) * k3 s) +
      (∫ s in z..Lh, ((s - z : ℝ) : ℂ) * k3 s) =
      ∫ s in (0 : ℝ)..Lh, ((|z - s| : ℝ) : ℂ) * k3 s) ∧
    (hexQuadForm k3 Lh).im = 0 := by
  constructor
  · intro z hz
    have hcont : ContinuousOn (fun s => ((|z - s| : ℝ) : ℂ) * k3 s) (Icc 0 Lh) :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id).abs).continuousOn).mul
        hk3_cont
    have h1 : ∫ s in (0 : ℝ)..z, ((z - s : ℝ) : ℂ) * k3 s =
        ∫ s in (0 : ℝ)..z, ((|z - s| : ℝ) : ℂ) * k3 s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hz.1] at hs
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
    have h2 : ∫ s in z..Lh, ((s - z : ℝ) : ℂ) * k3 s =
        ∫ s in z..Lh, ((|z - s| : ℝ) : ℂ) * k3 s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hz.2] at hs
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    rw [h1, h2]
    exact intervalIntegral.integral_add_adjacent_intervals
      ((hcont.mono (Icc_subset_Icc_right hz.2)).intervalIntegrable_of_Icc hz.1)
      ((hcont.mono (Icc_subset_Icc_left hz.1)).intervalIntegrable_of_Icc hz.2)
  · unfold hexQuadForm
    have him : (∫ z in (0 : ℝ)..Lh, ∫ s in (0 : ℝ)..Lh,
        ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s)).im = 0 := by
      have hcont2 : ContinuousOn
          (fun p : ℝ × ℝ => ((|p.1 - p.2| : ℝ) : ℂ) * k3 p.1 * star (k3 p.2))
          (Icc 0 Lh ×ˢ Icc 0 Lh) := by
        have ha : ContinuousOn (fun p : ℝ × ℝ => ((|p.1 - p.2| : ℝ) : ℂ)) (Icc 0 Lh ×ˢ Icc 0 Lh) :=
          (Complex.continuous_ofReal.comp ((continuous_fst.sub continuous_snd).abs)).continuousOn
        have hb : ContinuousOn (fun p : ℝ × ℝ => k3 p.1) (Icc 0 Lh ×ˢ Icc 0 Lh) :=
          hk3_cont.comp continuousOn_fst (fun p hp => hp.1)
        have hc : ContinuousOn (fun p : ℝ × ℝ => star (k3 p.2)) (Icc 0 Lh ×ˢ Icc 0 Lh) :=
          (Complex.continuous_conj.comp_continuousOn (hk3_cont.comp continuousOn_snd (fun p hp => hp.2)))
        exact (ha.mul hb).mul hc
      have hprod_int : Integrable
          (Function.uncurry fun z s : ℝ => ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s))
          ((volume.restrict (Ioc 0 Lh)).prod (volume.restrict (Ioc 0 Lh))) := by
        rw [Measure.prod_restrict]
        have hion : IntegrableOn
            (fun p : ℝ × ℝ => ((|p.1 - p.2| : ℝ) : ℂ) * k3 p.1 * star (k3 p.2))
            (Icc 0 Lh ×ˢ Icc 0 Lh) (volume.prod volume) :=
          hcont2.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
        exact hion.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      have hrew_int : (∫ z in (0 : ℝ)..Lh, ∫ s in (0 : ℝ)..Lh,
          ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s)) =
          ∫ z in Ioc 0 Lh, ∫ s in Ioc 0 Lh,
          ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s) := by
        rw [intervalIntegral.integral_of_le hLh]
        congr 1; funext z; exact intervalIntegral.integral_of_le hLh
      rw [hrew_int]
      have hswap : (∫ z in Ioc 0 Lh, ∫ s in Ioc 0 Lh,
          ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s)) =
          ∫ s in Ioc 0 Lh, ∫ z in Ioc 0 Lh,
          ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s) :=
        MeasureTheory.integral_integral_swap hprod_int
      have him_eq : (∫ z in Ioc 0 Lh, ∫ s in Ioc 0 Lh,
          ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s)).im =
          ∫ z in Ioc 0 Lh, ∫ s in Ioc 0 Lh, |z - s| * (k3 z * star (k3 s)).im := by
        have h1 := Complex.imCLM.integral_comp_comm
          (φ := fun z => ∫ s in Ioc 0 Lh, ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s))
          (hprod_int.integral_prod_left)
        change Complex.imCLM (∫ z in Ioc 0 Lh, ∫ s in Ioc 0 Lh,
          ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s)) = _
        rw [← h1]
        congr 1; funext z
        have hinner_int : Integrable (fun s => ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s))
            (volume.restrict (Ioc 0 Lh)) := by
          have hc : ContinuousOn (fun s => ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s)) (Icc 0 Lh) :=
            (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id).abs).continuousOn).mul
              continuousOn_const).mul (Complex.continuous_conj.comp_continuousOn hk3_cont)
          exact (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
        have h2 := Complex.imCLM.integral_comp_comm hinner_int
        simpa only [Complex.imCLM_apply, mul_assoc, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero] using h2.symm
      have him_swap : (∫ s in Ioc 0 Lh, ∫ z in Ioc 0 Lh,
          ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s)).im =
          -(∫ z in Ioc 0 Lh, ∫ s in Ioc 0 Lh, |z - s| * (k3 z * star (k3 s)).im) := by
        have hprod_sw : Integrable
            (Function.uncurry fun s z : ℝ => ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s))
            ((volume.restrict (Ioc 0 Lh)).prod (volume.restrict (Ioc 0 Lh))) := hprod_int.swap
        have h1 := Complex.imCLM.integral_comp_comm
          (φ := fun s => ∫ z in Ioc 0 Lh, ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s))
          (hprod_sw.integral_prod_left)
        change Complex.imCLM (∫ s in Ioc 0 Lh, ∫ z in Ioc 0 Lh,
          ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s)) = _
        rw [← h1]
        have hanti : ∀ s z : ℝ,
            (|z - s| * (k3 z * star (k3 s)).im) = -(|s - z| * (k3 s * star (k3 z)).im) := by
          intro s z
          rw [abs_sub_comm]
          have : (k3 z * star (k3 s)).im = -(k3 s * star (k3 z)).im := by
            simp [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
          rw [this]; ring
        have hinner : ∀ s : ℝ,
            Complex.imCLM (∫ z in Ioc 0 Lh, ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s)) =
            -(∫ z in Ioc 0 Lh, |s - z| * (k3 s * star (k3 z)).im) := by
          intro s
          have hinner_int : Integrable (fun z => ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s))
              (volume.restrict (Ioc 0 Lh)) := by
            have hc : ContinuousOn (fun z => ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s)) (Icc 0 Lh) :=
              (((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const).abs).continuousOn).mul
                hk3_cont).mul continuousOn_const
            exact (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
          have h2 := Complex.imCLM.integral_comp_comm hinner_int
          rw [← h2, ← MeasureTheory.integral_neg]
          congr 1; funext z
          simp only [Complex.imCLM_apply, mul_assoc, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]
          simpa only [Complex.mul_im] using hanti s z
        simp_rw [hinner, MeasureTheory.integral_neg]
      have hcongr := congr_arg Complex.im hswap
      rw [him_eq, him_swap] at hcongr
      rw [him_eq]
      linarith
    exact him

private lemma hex_lip_cont
    {Lh k3max : ℝ} (hLh : 0 ≤ Lh) (hk3max : 0 ≤ k3max)
    {k3 : ℝ → ℂ} (hk3_cont : ContinuousOn k3 (Icc 0 Lh))
    (hk3_bound : ∀ z ∈ Icc 0 Lh, ‖k3 z‖ ≤ k3max) :
    ContinuousOn (fun z => ∫ s in (0 : ℝ)..Lh, ((|z - s| : ℝ) : ℂ) * star (k3 s)) (Icc 0 Lh) := by
  rw [Metric.continuousOn_iff]
  intro z _ ε hε
  refine ⟨ε / (Lh * k3max + 1), by positivity, fun w _ hzw => ?_⟩
  have hi : ∀ u : ℝ, IntervalIntegrable
      (fun s => ((|u - s| : ℝ) : ℂ) * star (k3 s)) volume 0 Lh := fun u =>
    (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id).abs).continuousOn).mul
      (Complex.continuous_conj.comp_continuousOn hk3_cont)).intervalIntegrable_of_Icc hLh
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (hi w) (hi z)]
  have hnb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Lh)
    (C := |w - z| * k3max)
    (f := fun s => ((|w - s| : ℝ) : ℂ) * star (k3 s) - ((|z - s| : ℝ) : ℂ) * star (k3 s))
    (fun s hs => by
      rw [Set.uIoc_of_le hLh] at hs
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
      have htri : abs (|w - s| - |z - s|) ≤ |w - z| := by
        have := abs_abs_sub_abs_le_abs_sub (w - s) (z - s)
        simpa [sub_sub_sub_cancel_right] using this
      exact mul_le_mul htri (hk3_bound s ⟨hs.1.le, hs.2⟩) (norm_nonneg _) (abs_nonneg _))
  rw [sub_zero, abs_of_nonneg hLh] at hnb
  rw [Real.dist_eq] at hzw
  have h1 : |w - z| * k3max * Lh ≤ |w - z| * (Lh * k3max + 1) := by
    have : 0 ≤ |w - z| := abs_nonneg _; nlinarith
  have h2 : |w - z| * (Lh * k3max + 1) < ε := (lt_div_iff₀ (by positivity)).mp hzw
  linarith

/-- Theorem 6.1(ii), Eq. `eq:hex_ceiling`: Double-hexapole rigidity-squared ceiling and
bore-radius-independent leverage bound. -/
theorem law4_hexapole_ceiling
    {Lh e Bsat p0 Rc h0 αmax : ℝ}
    (hLh : 0 ≤ Lh) (he : 0 < e) (hBsat : 0 ≤ Bsat) (hp0 : 0 < p0)
    (hRc : 0 < Rc) (hh0 : 0 ≤ h0) (hα : 0 ≤ αmax) (hclear : h0 * αmax ≤ Rc)
    {k3 : ℝ → ℂ} (hk3_cont : ContinuousOn k3 (Icc 0 Lh))
    (hk3_bound : ∀ z ∈ Icc 0 Lh, ‖k3 z‖ ≤ e * Bsat / (p0 * Rc ^ 2)) :
    (|deltaCsHex h0 k3 Lh| ≤ (2 / 3 : ℝ) * (e * Bsat / (p0 * Rc ^ 2)) ^ 2 * Lh ^ 3 * h0 ^ 4) ∧
    (|deltaCsHex h0 k3 Lh| * αmax ^ 4 ≤ (2 / 3 : ℝ) * (e * Bsat / p0) ^ 2 * Lh ^ 3) := by
  set k3max := e * Bsat / (p0 * Rc ^ 2)
  have hk3max_nn : 0 ≤ k3max := by positivity
  have hQ_bound : |(hexQuadForm k3 Lh).re| ≤ k3max ^ 2 * (Lh ^ 3 / 3) := by
    refine le_trans (Complex.abs_re_le_norm _) ?_
    unfold hexQuadForm
    have hinner_bound : ∀ z ∈ Icc 0 Lh,
        ‖∫ s in (0 : ℝ)..Lh, ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s)‖ ≤
          ∫ s in (0 : ℝ)..Lh, |z - s| * k3max ^ 2 := by
      intro z hz
      refine le_trans (intervalIntegral.norm_integral_le_integral_norm hLh) ?_
      have hc1 : ContinuousOn (fun s => ‖((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s)‖) (Icc 0 Lh) := by
        have h' : ContinuousOn (fun s => ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s)) (Icc 0 Lh) :=
          (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id).abs).continuousOn).mul
            continuousOn_const).mul (Complex.continuous_conj.comp_continuousOn hk3_cont)
        exact h'.norm
      have hc2 : Continuous (fun s : ℝ => |z - s| * k3max ^ 2) := by fun_prop
      refine intervalIntegral.integral_mono_on hLh (hc1.intervalIntegrable_of_Icc hLh)
        (hc2.intervalIntegrable 0 Lh) fun s hs => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs, norm_star, mul_assoc]
      have hprod : ‖k3 z‖ * ‖k3 s‖ ≤ k3max ^ 2 := by
        rw [sq]; exact mul_le_mul (hk3_bound z hz) (hk3_bound s hs) (norm_nonneg _) hk3max_nn
      exact mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
    have houter : ‖∫ z in (0 : ℝ)..Lh, ∫ s in (0 : ℝ)..Lh,
        ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s)‖ ≤
        ∫ z in (0 : ℝ)..Lh, ∫ s in (0 : ℝ)..Lh, |z - s| * k3max ^ 2 := by
      refine le_trans (intervalIntegral.norm_integral_le_integral_norm hLh) ?_
      have hcont_outer : ContinuousOn
          (fun z => ‖∫ s in (0 : ℝ)..Lh, ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s)‖) (Icc 0 Lh) := by
        have heq : ∀ z : ℝ,
            (∫ s in (0 : ℝ)..Lh, ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s)) =
            k3 z * ∫ s in (0 : ℝ)..Lh, ((|z - s| : ℝ) : ℂ) * star (k3 s) := by
          intro z
          rw [← intervalIntegral.integral_const_mul]
          congr 1; funext s; ring
        simp_rw [heq]
        exact (hk3_cont.mul (hex_lip_cont hLh hk3max_nn hk3_cont hk3_bound)).norm
      have hc2 : IntervalIntegrable (fun z => ∫ s in (0 : ℝ)..Lh, |z - s| * k3max ^ 2) volume 0 Lh := by
        have : (fun z => ∫ s in (0 : ℝ)..Lh, |z - s| * k3max ^ 2) =
            fun z => (∫ s in (0 : ℝ)..Lh, |z - s|) * k3max ^ 2 := by
          funext z; exact intervalIntegral.integral_mul_const _ _
        rw [this]
        have heq_in : EqOn (fun z => (∫ s in (0 : ℝ)..Lh, |z - s|) * k3max ^ 2)
            (fun z => (z ^ 2 - Lh * z + Lh ^ 2 / 2) * k3max ^ 2) (Set.uIcc 0 Lh) := by
          intro z hz
          rw [Set.uIcc_of_le hLh] at hz
          dsimp only
          rw [abs_sub_inner_integral hLh hz]
        have hc_poly : IntervalIntegrable
            (fun z => (z ^ 2 - Lh * z + Lh ^ 2 / 2) * k3max ^ 2) volume 0 Lh :=
          (by fun_prop : Continuous fun z : ℝ => (z ^ 2 - Lh * z + Lh ^ 2 / 2) * k3max ^ 2).intervalIntegrable 0 Lh
        exact hc_poly.congr fun z hz => (heq_in (Set.uIoc_subset_uIcc hz)).symm
      exact intervalIntegral.integral_mono_on hLh (hcont_outer.intervalIntegrable_of_Icc hLh)
        hc2 hinner_bound
    refine le_trans houter ?_
    simp_rw [intervalIntegral.integral_mul_const]
    rw [abs_sub_double_integral Lh hLh]
    apply le_of_eq; ring
  have hfirst : |deltaCsHex h0 k3 Lh| ≤ (2 / 3 : ℝ) * k3max ^ 2 * Lh ^ 3 * h0 ^ 4 := by
    unfold deltaCsHex
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (pow_nonneg hh0 4)]
    have := mul_le_mul_of_nonneg_left hQ_bound (by positivity : 0 ≤ 2 * h0 ^ 4)
    linarith
  refine ⟨hfirst, ?_⟩
  have hmul := mul_le_mul_of_nonneg_right hfirst (pow_nonneg hα 4)
  have hpow4 : (h0 * αmax) ^ 4 ≤ Rc ^ 4 := pow_le_pow_left₀ (mul_nonneg hh0 hα) hclear 4
  have h2 : (2 / 3 : ℝ) * k3max ^ 2 * Lh ^ 3 * h0 ^ 4 * αmax ^ 4 =
      (2 / 3 : ℝ) * (e * Bsat / p0) ^ 2 * Lh ^ 3 * ((h0 * αmax) ^ 4 / Rc ^ 4) := by
    simp only [k3max]; field_simp [hp0.ne', hRc.ne']
  have hrat : (h0 * αmax) ^ 4 / Rc ^ 4 ≤ 1 := (div_le_one (pow_pos hRc 4)).mpr hpow4
  refine le_trans hmul ?_
  rw [h2]
  have hfac_nn : 0 ≤ (2 / 3 : ℝ) * (e * Bsat / p0) ^ 2 * Lh ^ 3 := by positivity
  nlinarith

/-- Theorem 6.1(ii), equality characterization for continuous `k₃` when `L_h, B_sat, h₀ > 0`. -/
theorem law4_hexapole_equality_iff
    {Lh k3max h0 : ℝ} (hLh : 0 < Lh) (hk3max : 0 < k3max) (hh0 : 0 < h0)
    {k3 : ℝ → ℂ} (hk3_cont : ContinuousOn k3 (Icc 0 Lh))
    (hk3_bound : ∀ z ∈ Icc 0 Lh, ‖k3 z‖ ≤ k3max) :
    |deltaCsHex h0 k3 Lh| = (2 / 3 : ℝ) * k3max ^ 2 * Lh ^ 3 * h0 ^ 4 ↔
      ∃ c0 : ℂ, ‖c0‖ = k3max ∧ ∀ z ∈ Icc 0 Lh, k3 z = c0 := by
  constructor
  · intro heq
    unfold deltaCsHex at heq
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (pow_pos hh0 4)] at heq
    have hQabs : |(hexQuadForm k3 Lh).re| = k3max ^ 2 * (Lh ^ 3 / 3) := by
      have h2h : 0 < 2 * h0 ^ 4 := by positivity
      nlinarith
    have hQsign : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * (hexQuadForm k3 Lh).re = k3max ^ 2 * (Lh ^ 3 / 3) := by
      rcases abs_cases (hexQuadForm k3 Lh).re with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ⟨1, Or.inl rfl, by linarith⟩
      · exact ⟨-1, Or.inr rfl, by linarith⟩
    rcases hQsign with ⟨σ, hσ, hQσ⟩
    have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    -- Non-negative continuous gap function g(z, s) = |z - s| * (k3max^2 - σ * Re(k3 z * star (k3 s)))
    set g : ℝ → ℝ → ℝ := fun z s => |z - s| * (k3max ^ 2 - σ * (k3 z * star (k3 s)).re)
    have hg_nn : ∀ z ∈ Icc 0 Lh, ∀ s ∈ Icc 0 Lh, 0 ≤ g z s := by
      intro z hz s hs
      have h1 : σ * (k3 z * star (k3 s)).re ≤ |(k3 z * star (k3 s)).re| := by
        rcases hσ with rfl | rfl
        · simpa using le_abs_self (k3 z * star (k3 s)).re
        · simpa using neg_le_abs (k3 z * star (k3 s)).re
      have h2 : |(k3 z * star (k3 s)).re| ≤ ‖k3 z‖ * ‖k3 s‖ := by
        refine le_trans (Complex.abs_re_le_norm _) ?_
        rw [norm_mul, norm_star]
      have h3 : ‖k3 z‖ * ‖k3 s‖ ≤ k3max ^ 2 := by
        rw [sq]; exact mul_le_mul (hk3_bound z hz) (hk3_bound s hs) (norm_nonneg _) hk3max.le
      exact mul_nonneg (abs_nonneg _) (by linarith)
    have hre_inner : ∀ z ∈ Icc 0 Lh,
        (∫ s in (0 : ℝ)..Lh, ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s)).re =
          ∫ s in (0 : ℝ)..Lh, |z - s| * (k3 z * star (k3 s)).re := by
      intro z _
      have hi : IntervalIntegrable (fun s => ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s)) volume 0 Lh :=
        ((((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id).abs).continuousOn).mul
          continuousOn_const).mul (Complex.continuous_conj.comp_continuousOn hk3_cont)).intervalIntegrable_of_Icc hLh.le
      have hcomm := Complex.reCLM.intervalIntegral_comp_comm hi
      change Complex.reCLM (∫ s in (0 : ℝ)..Lh, ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s)) = _
      rw [← hcomm]
      congr 1; funext s
      simp only [Complex.reCLM_apply, mul_assoc, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    have hre_outer : (hexQuadForm k3 Lh).re =
        ∫ z in (0 : ℝ)..Lh, ∫ s in (0 : ℝ)..Lh, |z - s| * (k3 z * star (k3 s)).re := by
      unfold hexQuadForm
      have hcont_in : ContinuousOn
          (fun z => ∫ s in (0 : ℝ)..Lh, ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s)) (Icc 0 Lh) := by
        have heq_f : ∀ z : ℝ,
            (∫ s in (0 : ℝ)..Lh, ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s)) =
            k3 z * ∫ s in (0 : ℝ)..Lh, ((|z - s| : ℝ) : ℂ) * star (k3 s) := by
          intro z; rw [← intervalIntegral.integral_const_mul]; congr 1; funext s; ring
        simp_rw [heq_f]
        exact hk3_cont.mul (hex_lip_cont hLh.le hk3max.le hk3_cont hk3_bound)
      have hcomm := Complex.reCLM.intervalIntegral_comp_comm
        (μ := volume) (hcont_in.intervalIntegrable_of_Icc hLh.le)
      change Complex.reCLM (∫ z in (0 : ℝ)..Lh, ∫ s in (0 : ℝ)..Lh,
        ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s)) = _
      rw [← hcomm]
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le hLh.le] at hz
      simpa only [Complex.reCLM_apply] using hre_inner z hz
    have hgap_int_zero : ∫ z in (0 : ℝ)..Lh, ∫ s in (0 : ℝ)..Lh, g z s = 0 := by
      have hsplit_in : ∀ z ∈ Set.uIcc (0 : ℝ) Lh,
          ∫ s in (0 : ℝ)..Lh, g z s =
          k3max ^ 2 * (∫ s in (0 : ℝ)..Lh, |z - s|) -
          σ * ∫ s in (0 : ℝ)..Lh, |z - s| * (k3 z * star (k3 s)).re := by
        intro z _
        have heq_g : ∀ s, g z s = k3max ^ 2 * |z - s| - σ * (|z - s| * (k3 z * star (k3 s)).re) :=
          fun s => by simp only [g]; ring
        simp_rw [heq_g]
        have h1 : IntervalIntegrable (fun s => k3max ^ 2 * |z - s|) volume 0 Lh :=
          (by fun_prop : Continuous fun s : ℝ => k3max ^ 2 * |z - s|).intervalIntegrable 0 Lh
        have h2 : IntervalIntegrable (fun s => |z - s| * (k3 z * star (k3 s)).re) volume 0 Lh := by
          have hc : ContinuousOn (fun s => |z - s| * (k3 z * star (k3 s)).re) (Icc 0 Lh) :=
            ((continuous_const.sub continuous_id).abs.continuousOn).mul
              (Complex.continuous_re.comp_continuousOn
                (continuousOn_const.mul (Complex.continuous_conj.comp_continuousOn hk3_cont)))
          exact hc.intervalIntegrable_of_Icc hLh.le
        rw [intervalIntegral.integral_sub h1 (h2.const_mul σ),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_congr hsplit_in]
      have hint_A : IntervalIntegrable (fun z => k3max ^ 2 * ∫ s in (0 : ℝ)..Lh, |z - s|) volume 0 Lh := by
        have hc : IntervalIntegrable
            (fun z => k3max ^ 2 * (z ^ 2 - Lh * z + Lh ^ 2 / 2)) volume 0 Lh :=
          (by fun_prop : Continuous fun z : ℝ => k3max ^ 2 * (z ^ 2 - Lh * z + Lh ^ 2 / 2)).intervalIntegrable 0 Lh
        exact hc.congr fun z hz => by
          rw [Set.uIoc_of_le hLh.le] at hz
          rw [abs_sub_inner_integral hLh.le ⟨hz.1.le, hz.2⟩]
      have hint_B : IntervalIntegrable
          (fun z => ∫ s in (0 : ℝ)..Lh, |z - s| * (k3 z * star (k3 s)).re) volume 0 Lh := by
        have hc_re : ContinuousOn
            (fun z => (∫ s in (0 : ℝ)..Lh, ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s)).re) (Icc 0 Lh) := by
          have heq_f : ∀ z : ℝ,
              (∫ s in (0 : ℝ)..Lh, ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s)) =
              k3 z * ∫ s in (0 : ℝ)..Lh, ((|z - s| : ℝ) : ℂ) * star (k3 s) := by
            intro z; rw [← intervalIntegral.integral_const_mul]; congr 1; funext s; ring
          have hcm : ContinuousOn
              (fun z => (k3 z * ∫ s in (0 : ℝ)..Lh, ((|z - s| : ℝ) : ℂ) * star (k3 s)).re) (Icc 0 Lh) :=
            Complex.continuous_re.comp_continuousOn
              (hk3_cont.mul (hex_lip_cont hLh.le hk3max.le hk3_cont hk3_bound))
          simpa only [heq_f] using hcm
        have hint_re : IntervalIntegrable
            (fun z => (∫ s in (0 : ℝ)..Lh, ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s)).re) volume 0 Lh :=
          hc_re.intervalIntegrable_of_Icc hLh.le
        exact hint_re.congr fun z hz => by
          rw [Set.uIoc_of_le hLh.le] at hz
          exact (hre_inner z ⟨hz.1.le, hz.2⟩)
      rw [intervalIntegral.integral_sub hint_A (hint_B.const_mul σ),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          abs_sub_double_integral Lh hLh.le, ← hre_outer]
      linarith
    -- Every inner integral G(z) = ∫ s, g z s is continuous and ≥ 0 on [0, Lh], so G(z) = 0 for all z
    have hG_zero : ∀ z ∈ Icc 0 Lh, ∫ s in (0 : ℝ)..Lh, g z s = 0 := by
      -- Since G(z) = k3max^2 * (z^2 - Lh z + Lh^2/2) - σ * Re(inner(z)) is continuous on [0, Lh]
      have hG_cont : ContinuousOn (fun z => ∫ s in (0 : ℝ)..Lh, g z s) (Icc 0 Lh) := by
        have hG_eq : EqOn (fun z => ∫ s in (0 : ℝ)..Lh, g z s)
            (fun z => k3max ^ 2 * (z ^ 2 - Lh * z + Lh ^ 2 / 2) -
              σ * (k3 z * ∫ s in (0 : ℝ)..Lh, ((|z - s| : ℝ) : ℂ) * star (k3 s)).re) (Icc 0 Lh) := by
          intro z hz
          have heq_g : ∀ s, g z s = k3max ^ 2 * |z - s| - σ * (|z - s| * (k3 z * star (k3 s)).re) :=
            fun s => by simp only [g]; ring
          simp_rw [heq_g]
          have h1 : IntervalIntegrable (fun s => k3max ^ 2 * |z - s|) volume 0 Lh :=
            (by fun_prop : Continuous fun s : ℝ => k3max ^ 2 * |z - s|).intervalIntegrable 0 Lh
          have h2 : IntervalIntegrable (fun s => |z - s| * (k3 z * star (k3 s)).re) volume 0 Lh :=
            (((continuous_const.sub continuous_id).abs.continuousOn).mul
              (Complex.continuous_re.comp_continuousOn
                (continuousOn_const.mul (Complex.continuous_conj.comp_continuousOn hk3_cont)))).intervalIntegrable_of_Icc hLh.le
          rw [intervalIntegral.integral_sub h1 (h2.const_mul σ),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
              abs_sub_inner_integral hLh.le hz, ← hre_inner z hz]
          congr 2; rw [← intervalIntegral.integral_const_mul]
          congr 1; refine intervalIntegral.integral_congr fun s _ => by ring
        have hpoly : ContinuousOn (fun z => k3max ^ 2 * (z ^ 2 - Lh * z + Lh ^ 2 / 2)) (Icc 0 Lh) :=
          (by fun_prop : Continuous fun z : ℝ => k3max ^ 2 * (z ^ 2 - Lh * z + Lh ^ 2 / 2)).continuousOn
        exact (hpoly.sub (continuousOn_const.mul
          (Complex.continuous_re.comp_continuousOn
            (hk3_cont.mul (hex_lip_cont hLh.le hk3max.le hk3_cont hk3_bound))))).congr hG_eq
      have hG_nn : ∀ z ∈ Icc 0 Lh, 0 ≤ ∫ s in (0 : ℝ)..Lh, g z s := fun z hz =>
        intervalIntegral.integral_nonneg hLh.le fun s hs => hg_nn z hz s hs
      intro z hz
      by_contra hne
      have hpos : 0 < ∫ s in (0 : ℝ)..Lh, g z s := lt_of_le_of_ne (hG_nn z hz) (Ne.symm hne)
      have hlt := intervalIntegral.integral_pos hLh hG_cont (fun x hx => hG_nn x (Ioc_subset_Icc_self hx))
        ⟨z, hz, hpos⟩
      linarith
    -- For each z ∈ [0, Lh], s ↦ g z s is continuous and ≥ 0 on [0, Lh] with integral 0, so g z s = 0!
    have hg_zero : ∀ z ∈ Icc 0 Lh, ∀ s ∈ Icc 0 Lh, g z s = 0 := by
      intro z hz s hs
      have hgs_cont : ContinuousOn (g z) (Icc 0 Lh) :=
        ((continuous_const.sub continuous_id).abs.continuousOn).mul
          (continuousOn_const.sub (continuousOn_const.mul
            (Complex.continuous_re.comp_continuousOn
              (continuousOn_const.mul (Complex.continuous_conj.comp_continuousOn hk3_cont)))))
      by_contra hne
      have hpos : 0 < g z s := lt_of_le_of_ne (hg_nn z hz s hs) (Ne.symm hne)
      have hlt := intervalIntegral.integral_pos hLh hgs_cont
        (fun x hx => hg_nn z hz x (Ioc_subset_Icc_self hx)) ⟨s, hs, hpos⟩
      linarith [hG_zero z hz]
    -- Hence for all z ≠ s in [0, Lh], σ * Re(k3 z * star (k3 s)) = k3max^2
    have hre_eq_ne : ∀ z ∈ Icc 0 Lh, ∀ s ∈ Icc 0 Lh, z ≠ s →
        σ * (k3 z * star (k3 s)).re = k3max ^ 2 := by
      intro z hz s hs hne
      have h0 := hg_zero z hz s hs
      simp only [g, mul_eq_zero, abs_eq_zero, sub_eq_zero] at h0
      rcases h0 with hzs | heq2
      · exact absurd hzs hne
      · linarith
    -- Take s = Lh, z = 0 (≠ since 0 < Lh), and also s = 0, z = Lh/2 to pin down k3(z) = k3(0) = c0
    have h0_mem : (0 : ℝ) ∈ Icc 0 Lh := left_mem_Icc.mpr hLh.le
    have hL_mem : Lh ∈ Icc 0 Lh := right_mem_Icc.mpr hLh.le
    have h0L := hre_eq_ne 0 h0_mem Lh hL_mem hLh.ne
    have hnorm0 : ‖k3 0‖ = k3max := by
      have hle : ‖k3 0‖ ≤ k3max := hk3_bound 0 h0_mem
      have hleL : ‖k3 Lh‖ ≤ k3max := hk3_bound Lh hL_mem
      have hprod : k3max ^ 2 ≤ ‖k3 0‖ * ‖k3 Lh‖ := by
        have h1 : σ * (k3 0 * star (k3 Lh)).re ≤ |(k3 0 * star (k3 Lh)).re| := by
          rcases hσ with rfl | rfl
          · rw [one_mul]; exact le_abs_self _
          · rw [neg_one_mul]; exact neg_le_abs _
        have h2 : |(k3 0 * star (k3 Lh)).re| ≤ ‖k3 0‖ * ‖k3 Lh‖ := by
          refine le_trans (Complex.abs_re_le_norm _) ?_; rw [norm_mul, norm_star]
        linarith
      nlinarith [norm_nonneg (k3 0), norm_nonneg (k3 Lh)]
    have hmid_mem : Lh / 2 ∈ Icc 0 Lh := ⟨by linarith, by linarith⟩
    have h0mid : σ * (k3 0 * star (k3 (Lh / 2))).re = k3max ^ 2 :=
      hre_eq_ne 0 h0_mem (Lh / 2) hmid_mem (by linarith)
    have hLmid : σ * (k3 Lh * star (k3 (Lh / 2))).re = k3max ^ 2 :=
      hre_eq_ne Lh hL_mem (Lh / 2) hmid_mem (by linarith)
    have hdiff_zero : ∀ u v : ℂ, ‖u‖ ≤ k3max → ‖v‖ ≤ k3max →
        (u * star v).re = k3max ^ 2 → u = v := by
      intro u v hu hv hre
      have hsq : ‖u - v‖ ^ 2 ≤ 0 := by
        have hexp : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (u * star v).re := by
          simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
            Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def,
            Complex.conj_re, Complex.conj_im]; ring
        have h1 : ‖u‖ ^ 2 ≤ k3max ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
        have h2 : ‖v‖ ^ 2 ≤ k3max ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
        linarith
      have h0 : ‖u - v‖ = 0 := by nlinarith [norm_nonneg (u - v)]
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    have hσ_one : σ = 1 := by
      rcases hσ with rfl | rfl
      · rfl
      · exfalso
        have h1 : k3 0 = -(k3 Lh) := hdiff_zero (k3 0) (-(k3 Lh)) (hk3_bound 0 h0_mem)
          (by rw [norm_neg]; exact hk3_bound Lh hL_mem)
          (by simp only [star_neg, mul_neg, Complex.neg_re]; linarith)
        have h2 : k3 0 = -(k3 (Lh / 2)) := hdiff_zero (k3 0) (-(k3 (Lh / 2))) (hk3_bound 0 h0_mem)
          (by rw [norm_neg]; exact hk3_bound (Lh / 2) hmid_mem)
          (by simp only [star_neg, mul_neg, Complex.neg_re]; linarith)
        have h3 : k3 Lh = -(k3 (Lh / 2)) := hdiff_zero (k3 Lh) (-(k3 (Lh / 2))) (hk3_bound Lh hL_mem)
          (by rw [norm_neg]; exact hk3_bound (Lh / 2) hmid_mem)
          (by simp only [star_neg, mul_neg, Complex.neg_re]; linarith)
        have h0_eq : k3 0 = 0 := by
          have h2eq : k3 0 + k3 0 = 0 := by
            calc k3 0 + k3 0 = -(k3 Lh) + -(k3 (Lh / 2)) := by rw [← h1, ← h2]
              _ = -(-(k3 (Lh / 2))) + -(k3 (Lh / 2)) := by rw [h3]
              _ = 0 := by ring
          have h2ne : (2 : ℂ) ≠ 0 := by norm_num
          have hmul2 : (2 : ℂ) * k3 0 = 0 := by linear_combination h2eq
          exact (mul_eq_zero.mp hmul2).resolve_left h2ne
        rw [h0_eq, norm_zero] at hnorm0
        linarith
    subst hσ_one
    refine ⟨k3 0, hnorm0, fun z hz => ?_⟩
    by_cases hz0 : z = 0
    · rw [hz0]
    · exact hdiff_zero (k3 z) (k3 0) (hk3_bound z hz) (hk3_bound 0 h0_mem)
        (by simpa using hre_eq_ne z hz 0 h0_mem hz0)
  · rintro ⟨c0, hc0_norm, hc0_eq⟩
    unfold deltaCsHex hexQuadForm
    have hconst_in : ∀ z ∈ Set.uIcc (0 : ℝ) Lh,
        (∫ s in (0 : ℝ)..Lh, ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s)) =
        (((k3max ^ 2 * ∫ s in (0 : ℝ)..Lh, |z - s| : ℝ) : ℂ)) := by
      intro z hz
      rw [Set.uIcc_of_le hLh.le] at hz
      have hcongr : EqOn (fun s => ((|z - s| : ℝ) : ℂ) * k3 z * star (k3 s))
          (fun s => ((k3max ^ 2 * |z - s| : ℝ) : ℂ)) (Set.uIcc 0 Lh) := by
        intro s hs
        rw [Set.uIcc_of_le hLh.le] at hs
        dsimp only
        rw [hc0_eq z hz, hc0_eq s hs]
        have hc0_mul : c0 * star c0 = ((k3max ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc0_norm]
        calc ((|z - s| : ℝ) : ℂ) * c0 * star c0
            = ((|z - s| : ℝ) : ℂ) * (c0 * star c0) := by ring
          _ = ((|z - s| : ℝ) : ℂ) * ((k3max ^ 2 : ℝ) : ℂ) := by rw [hc0_mul]
          _ = ((k3max ^ 2 * |z - s| : ℝ) : ℂ) := by push_cast; ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_ofReal,
          intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_congr hconst_in, intervalIntegral.integral_ofReal]
    simp only [Complex.ofReal_re]
    rw [intervalIntegral.integral_const_mul, abs_sub_double_integral Lh hLh.le]
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (pow_pos hh0 4), abs_of_pos (by positivity)]
    ring

/-- Theorem 6.1(ii), relativistic scaling crossover rigidity:
equality and strict-inequality characterization comparing the octupole and double-hexapole
ceilings against `crossoverRigidity Bsat Lh Rc Lc`. -/
theorem law4_relativistic_crossover
    {e Bsat p0 Rc Lc Lh : ℝ}
    (he : 0 < e) (hBsat : 0 < Bsat) (hp0 : 0 < p0)
    (hRc : 0 < Rc) (hLc : 0 < Lc) (_hLh : 0 < Lh) :
    ((3 / 8 : ℝ) * (e * Bsat * Rc * Lc / p0) = (2 / 3 : ℝ) * (e * Bsat / p0) ^ 2 * Lh ^ 3 ↔
      p0 / e = crossoverRigidity Bsat Lh Rc Lc) ∧
    ((2 / 3 : ℝ) * (e * Bsat / p0) ^ 2 * Lh ^ 3 < (3 / 8 : ℝ) * (e * Bsat * Rc * Lc / p0) ↔
      crossoverRigidity Bsat Lh Rc Lc < p0 / e) ∧
    ((3 / 8 : ℝ) * (e * Bsat * Rc * Lc / p0) < (2 / 3 : ℝ) * (e * Bsat / p0) ^ 2 * Lh ^ 3 ↔
      p0 / e < crossoverRigidity Bsat Lh Rc Lc) := by
  unfold crossoverRigidity
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> intro h
    · field_simp [he.ne', hBsat.ne', hp0.ne', hRc.ne', hLc.ne'] at h ⊢; nlinarith
    · field_simp [he.ne', hBsat.ne', hp0.ne', hRc.ne', hLc.ne'] at h ⊢; nlinarith
  · constructor <;> intro h
    · rw [div_lt_div_iff₀ (by positivity) he]
      have hmul := mul_lt_mul_of_pos_right h (by positivity : 0 < 24 * p0 ^ 2)
      have h1 : (2 / 3 : ℝ) * (e * Bsat / p0) ^ 2 * Lh ^ 3 * (24 * p0 ^ 2) =
          16 * e ^ 2 * Bsat ^ 2 * Lh ^ 3 := by field_simp [hp0.ne']; ring
      have h2 : (3 / 8 : ℝ) * (e * Bsat * Rc * Lc / p0) * (24 * p0 ^ 2) =
          9 * e * Bsat * Rc * Lc * p0 := by field_simp [hp0.ne']; ring
      rw [h1, h2] at hmul
      nlinarith [mul_pos he hBsat]
    · rw [div_lt_div_iff₀ (by positivity) he] at h
      have hmul : 16 * e ^ 2 * Bsat ^ 2 * Lh ^ 3 < 9 * e * Bsat * Rc * Lc * p0 := by
        nlinarith [mul_pos he hBsat]
      have hdiv := div_lt_div_of_pos_right hmul (by positivity : 0 < 24 * p0 ^ 2)
      refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq hdiv ?_)
      · field_simp [hp0.ne']; ring
      · field_simp [hp0.ne']; ring
  · constructor <;> intro h
    · rw [div_lt_div_iff₀ he (by positivity)]
      have hmul := mul_lt_mul_of_pos_right h (by positivity : 0 < 24 * p0 ^ 2)
      have h1 : (2 / 3 : ℝ) * (e * Bsat / p0) ^ 2 * Lh ^ 3 * (24 * p0 ^ 2) =
          16 * e ^ 2 * Bsat ^ 2 * Lh ^ 3 := by field_simp [hp0.ne']; ring
      have h2 : (3 / 8 : ℝ) * (e * Bsat * Rc * Lc / p0) * (24 * p0 ^ 2) =
          9 * e * Bsat * Rc * Lc * p0 := by field_simp [hp0.ne']; ring
      rw [h1, h2] at hmul
      nlinarith [mul_pos he hBsat]
    · rw [div_lt_div_iff₀ he (by positivity)] at h
      have hmul : 9 * e * Bsat * Rc * Lc * p0 < 16 * e ^ 2 * Bsat ^ 2 * Lh ^ 3 := by
        nlinarith [mul_pos he hBsat]
      have hdiv := div_lt_div_of_pos_right hmul (by positivity : 0 < 24 * p0 ^ 2)
      refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq hdiv ?_)
      · field_simp [hp0.ne']; ring
      · field_simp [hp0.ne']; ring

end ChargedParticleOptics
