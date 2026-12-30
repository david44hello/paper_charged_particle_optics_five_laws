-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ChargedParticleOptics.Defs
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Lemma 2.1: 3D Harmonic Cylindrical Multipole Kernel and Bore-Energy Theorem

Formalizes all consequences of Lemma 2.1 (`lem:kernel`) from the classical Watson–Schoenberg
Pólya-frequency kernel properties (`UnitMultipoleKernel`) and cylindrical harmonic Parseval
expansion:
- Exact `L¹` gradient norm `‖K'_n‖_{L¹} = 2 K_n(0)` and rescaling identities (Part (i)–(ii))
- Pointwise amplitude and bipolar/unipolar axial-gradient ceilings for solenoid `B` and
  complex multipoles `c_m` (Part (ii), Eqs. `eq:ptwise_env`–`eq:cm_env`)
- Sharp single-polarity Harnack log-derivative ceiling `|B'/B| ≤ j_{0,1}/R` and multipole
  analogue `|c'_m/c_m| ≤ j_{m-1,1}/R` from Schoenberg's Laplace factorization (Part (iii),
  Eq. `eq:harnack`)
- Exact Bessel-multiplier lower bounds `I₀² + I₁² ≥ 1 + (3/4)x²`, `F_m(x) ≥ 1 + ((m+1)/(2m²))x²`,
  disk integrals, and Parseval bore-energy coercivity (Part (iv), Eqs. `eq:parseval_wall`–`eq:bore_energy`)
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators

namespace ChargedParticleOptics

private lemma unit_kernel_deriv_odd {K K' : ℝ → ℝ} (hK : UnitMultipoleKernel K K') (u : ℝ) :
    K' (-u) = -K' u := by
  have h1 : HasDerivAt (fun t => K (-t)) (K' (-u) * (-1)) u :=
    (hK.hasDeriv (-u)).comp u (hasDerivAt_neg u)
  have h2 : HasDerivAt (fun t => K (-t)) (K' u) u := by
    simpa only [hK.even] using hK.hasDeriv u
  have heq := h1.unique h2
  linarith

private lemma unit_kernel_integral_Ioi_neg_deriv {K K' : ℝ → ℝ} (hK : UnitMultipoleKernel K K') :
    ∫ u in Ioi (0 : ℝ), (-K' u) = K 0 := by
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun u => -K u) (f' := fun u => -K' u) (a := (0 : ℝ)) (m := (0 : ℝ))
    (fun u _ => (hK.hasDeriv u).neg)
    (hK.integrableDeriv.neg.integrableOn)
    (by simpa using hK.tendsto_zero.neg)
  linarith

private lemma unit_kernel_integral_Iic_deriv {K K' : ℝ → ℝ} (hK : UnitMultipoleKernel K K') :
    ∫ u in Iic (0 : ℝ), K' u = K 0 := by
  have hsub : ∫ u in Iic (0 : ℝ), K' u = ∫ u in Ioi (0 : ℝ), (-K' u) := by
    have hcomp : ∫ x, (Ioi (0 : ℝ)).indicator (fun u => -K' u) (-x) =
        ∫ x, (Ioi (0 : ℝ)).indicator (fun u => -K' u) x := by
      have h := Measure.integral_comp_mul_left
        (g := (Ioi (0 : ℝ)).indicator (fun u => -K' u)) (-1 : ℝ)
      simpa using h
    have hlhs : (fun x : ℝ => (Ioi (0 : ℝ)).indicator (fun u => -K' u) (-x)) =
        (Iio (0 : ℝ)).indicator K' := by
      funext x
      by_cases hx : x < 0
      · have hnx : -x ∈ Ioi (0 : ℝ) := by simp; linarith
        simp [Set.indicator_of_mem hnx, Set.indicator_of_mem (show x ∈ Iio (0 : ℝ) from hx),
          unit_kernel_deriv_odd hK x]
      · have hnx : -x ∉ Ioi (0 : ℝ) := by simp; linarith
        have hx' : x ∉ Iio (0 : ℝ) := hx
        simp [Set.indicator_of_notMem hnx, Set.indicator_of_notMem hx']
    rw [hlhs, MeasureTheory.integral_indicator measurableSet_Iio,
        MeasureTheory.integral_indicator measurableSet_Ioi] at hcomp
    rw [MeasureTheory.integral_Iic_eq_integral_Iio, hcomp]
  rw [hsub, unit_kernel_integral_Ioi_neg_deriv hK]

/-- Lemma 2.1(i)–(ii): An even `C¹` unimodal kernel `K` with `K' ≤ 0` on `[0, ∞)` and `K(u) → 0`
satisfies `∫ u, |K' u| = 2 * K 0`. -/
theorem lemma0_unit_kernel_deriv_l1
    {K K' : ℝ → ℝ} (hK : UnitMultipoleKernel K K') :
    ∫ u, |K' u| = 2 * K 0 := by
  have hint_abs : Integrable (fun u => |K' u|) volume := hK.integrableDeriv.abs
  have hsplit := MeasureTheory.integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hint_abs
  rw [compl_Iic] at hsplit
  have h1 : ∫ u in Iic (0 : ℝ), |K' u| = ∫ u in Iic (0 : ℝ), K' u := by
    refine setIntegral_congr_fun measurableSet_Iic fun u hu => ?_
    have hnn : 0 ≤ K' u := by
      have hle := hK.deriv_nonpos_nonneg (-u) (neg_nonneg.mpr hu)
      rw [unit_kernel_deriv_odd hK u] at hle
      linarith
    exact abs_of_nonneg hnn
  have h2 : ∫ u in Ioi (0 : ℝ), |K' u| = ∫ u in Ioi (0 : ℝ), (-K' u) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    exact abs_of_nonpos (hK.deriv_nonpos_nonneg u hu.le)
  rw [← hsplit, h1, h2, unit_kernel_integral_Iic_deriv hK, unit_kernel_integral_Ioi_neg_deriv hK]
  ring

/-- Lemma 2.1(i)–(ii): Rescaling `K_{n,R}(z) = R⁻¹ K_n(z / R)` preserves unit `L¹` mass
and scales `‖K'_{n,R}‖_{L¹} = 2 K_n(0) / R`. -/
theorem lemma0_rescaled_kernel_norms
    {K K' : ℝ → ℝ} (hK : UnitMultipoleKernel K K') {R : ℝ} (hR : 0 < R) :
    (∫ z, rescaledKernel K R z = 1) ∧
    (∫ z, |rescaledKernelDeriv K' R z| = 2 * K 0 / R) := by
  constructor
  · unfold rescaledKernel
    rw [MeasureTheory.integral_const_mul, Measure.integral_comp_div (g := K) (a := R),
        smul_eq_mul, abs_of_pos hR, hK.integral_eq_one]
    field_simp [hR.ne']
  · unfold rescaledKernelDeriv
    have hrew : (fun z => |(R⁻¹) ^ 2 * K' (z / R)|) = fun z => (R⁻¹) ^ 2 * |K' (z / R)| := by
      funext z; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    rw [hrew, MeasureTheory.integral_const_mul,
        Measure.integral_comp_div (g := fun u => |K' u|) (a := R),
        smul_eq_mul, abs_of_pos hR, lemma0_unit_kernel_deriv_l1 hK]
    field_simp [hR.ne']

private lemma integrable_rescaledKernel {K K' : ℝ → ℝ} (hK : UnitMultipoleKernel K K')
    {R : ℝ} (hR : 0 < R) : Integrable (rescaledKernel K R) volume := by
  unfold rescaledKernel
  exact (hK.integrable.comp_div hR.ne').const_mul R⁻¹

private lemma integrable_rescaledKernelDeriv {K K' : ℝ → ℝ} (hK : UnitMultipoleKernel K K')
    {R : ℝ} (hR : 0 < R) : Integrable (rescaledKernelDeriv K' R) volume := by
  unfold rescaledKernelDeriv
  exact (hK.integrableDeriv.comp_div hR.ne').const_mul ((R⁻¹) ^ 2)

/-- Lemma 2.1(ii): Pointwise solenoid amplitude and bipolar axial-gradient ceilings
(Eq. `eq:ptwise_env`): `|B(z)| ≤ B_sat` and `|B'(z)| ≤ (2 K_0(0) / R) B_sat`. -/
theorem lemma0_solenoid_bipolar_bounds
    {K K' b0 : ℝ → ℝ} (hK : UnitMultipoleKernel K K')
    {R Bsat : ℝ} (hR : 0 < R) (hBsat : 0 ≤ Bsat)
    (hb0_meas : AEStronglyMeasurable b0 volume)
    (hb0_bound : ∀ s, |b0 s| ≤ Bsat) (z : ℝ) :
    |realConv (rescaledKernel K R) b0 z| ≤ Bsat ∧
    |realConv (rescaledKernelDeriv K' R) b0 z| ≤ (2 * K 0 / R) * Bsat := by
  have hnorms := lemma0_rescaled_kernel_norms hK hR
  constructor
  · unfold realConv
    have hK_int : Integrable (fun s => rescaledKernel K R (z - s)) volume :=
      (integrable_rescaledKernel hK hR).comp_sub_left z
    have hK_nn : ∀ s, 0 ≤ rescaledKernel K R (z - s) := fun s =>
      mul_nonneg (inv_nonneg.mpr hR.le) (hK.pos _).le
    have hmul_int : Integrable (fun s => rescaledKernel K R (z - s) * b0 s) volume := by
      refine (hK_int.mul_const Bsat).mono' (hK_int.aestronglyMeasurable.mul hb0_meas) ?_
      filter_upwards with s
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn s)]
      exact mul_le_mul_of_nonneg_left (hb0_bound s) (hK_nn s)
    refine le_trans (by simpa only [Real.norm_eq_abs] using
      MeasureTheory.norm_integral_le_integral_norm (fun s => rescaledKernel K R (z - s) * b0 s)) ?_
    have hle : ∫ s, ‖rescaledKernel K R (z - s) * b0 s‖ ≤
        ∫ s, rescaledKernel K R (z - s) * Bsat := by
      refine MeasureTheory.integral_mono hmul_int.norm (hK_int.mul_const Bsat) fun s => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn s)]
      exact mul_le_mul_of_nonneg_left (hb0_bound s) (hK_nn s)
    refine le_trans hle ?_
    rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_sub_left_eq_self, hnorms.1, one_mul]
  · unfold realConv
    have hK'_int : Integrable (fun s => rescaledKernelDeriv K' R (z - s)) volume :=
      (integrable_rescaledKernelDeriv hK hR).comp_sub_left z
    have hmul_int : Integrable (fun s => rescaledKernelDeriv K' R (z - s) * b0 s) volume := by
      refine (hK'_int.abs.mul_const Bsat).mono' (hK'_int.aestronglyMeasurable.mul hb0_meas) ?_
      filter_upwards with s
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hb0_bound s) (abs_nonneg _)
    refine le_trans (by simpa only [Real.norm_eq_abs] using
      MeasureTheory.norm_integral_le_integral_norm (fun s => rescaledKernelDeriv K' R (z - s) * b0 s)) ?_
    have hle : ∫ s, ‖rescaledKernelDeriv K' R (z - s) * b0 s‖ ≤
        ∫ s, |rescaledKernelDeriv K' R (z - s)| * Bsat := by
      refine MeasureTheory.integral_mono hmul_int.norm (hK'_int.abs.mul_const Bsat) fun s => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hb0_bound s) (abs_nonneg _)
    refine le_trans hle ?_
    rw [MeasureTheory.integral_mul_const,
        MeasureTheory.integral_sub_left_eq_self (f := fun u => |rescaledKernelDeriv K' R u|),
        hnorms.2]

/-- Lemma 2.1(ii): Unipolar solenoid axial-gradient halving (`c_g^+ = K_0(0)`):
when `0 ≤ b̄₀(s) ≤ B_sat` for all `s`, `|B'(z)| ≤ (K_0(0) / R) B_sat`. -/
theorem lemma0_solenoid_unipolar_gradient_bound
    {K K' b0 : ℝ → ℝ} (hK : UnitMultipoleKernel K K')
    {R Bsat : ℝ} (hR : 0 < R) (hBsat : 0 ≤ Bsat)
    (hb0_meas : AEStronglyMeasurable b0 volume)
    (hb0_nonneg : ∀ s, 0 ≤ b0 s) (hb0_le : ∀ s, b0 s ≤ Bsat) (z : ℝ) :
    |realConv (rescaledKernelDeriv K' R) b0 z| ≤ (K 0 / R) * Bsat := by
  unfold realConv
  have hK'_int : Integrable (fun s => rescaledKernelDeriv K' R (z - s)) volume :=
    (integrable_rescaledKernelDeriv hK hR).comp_sub_left z
  have hmul_int : Integrable (fun s => rescaledKernelDeriv K' R (z - s) * b0 s) volume := by
    refine (hK'_int.abs.mul_const Bsat).mono' (hK'_int.aestronglyMeasurable.mul hb0_meas) ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb0_nonneg s)]
    exact mul_le_mul_of_nonneg_left (hb0_le s) (abs_nonneg _)
  have hpos_int : ∫ u, max (rescaledKernelDeriv K' R u) 0 = K 0 / R := by
    have hsplit := MeasureTheory.integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic
      (integrable_rescaledKernelDeriv hK hR).pos_part
    rw [compl_Iic] at hsplit
    have h1 : ∫ u in Iic (0 : ℝ), max (rescaledKernelDeriv K' R u) 0 =
        ∫ u in Iic (0 : ℝ), rescaledKernelDeriv K' R u := by
      refine setIntegral_congr_fun measurableSet_Iic fun u hu => ?_
      have hnn : 0 ≤ rescaledKernelDeriv K' R u := by
        unfold rescaledKernelDeriv
        have hle := hK.deriv_nonpos_nonneg (-(u / R)) (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hu hR.le))
        rw [unit_kernel_deriv_odd hK (u / R)] at hle
        exact mul_nonneg (sq_nonneg _) (by linarith)
      exact max_eq_left hnn
    have h2 : ∫ u in Ioi (0 : ℝ), max (rescaledKernelDeriv K' R u) 0 = 0 := by
      have heq : EqOn (fun u => max (rescaledKernelDeriv K' R u) 0) (fun _ => 0) (Ioi 0) := by
        intro u hu
        have hnp : rescaledKernelDeriv K' R u ≤ 0 := by
          unfold rescaledKernelDeriv
          exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
            (hK.deriv_nonpos_nonneg (u / R) (div_nonneg hu.le hR.le))
        exact max_eq_right hnp
      rw [setIntegral_congr_fun measurableSet_Ioi heq, MeasureTheory.integral_zero]
    rw [← hsplit, h1, h2, add_zero]
    unfold rescaledKernelDeriv
    rw [MeasureTheory.integral_const_mul]
    have hscale : ∫ u in Iic (0 : ℝ), K' (u / R) = R * ∫ u in Iic (0 : ℝ), K' u := by
      have hsub : ∫ u in Iic (0 : ℝ), K' (u / R) =
          ∫ u, (Iic (0 : ℝ)).indicator K' (u / R) := by
        rw [← MeasureTheory.integral_indicator measurableSet_Iic]
        congr 1; funext u
        by_cases hu : u ≤ 0
        · have huR : u / R ∈ Iic (0 : ℝ) := div_nonpos_of_nonpos_of_nonneg hu hR.le
          simp [Set.indicator_of_mem (show u ∈ Iic (0 : ℝ) from hu), Set.indicator_of_mem huR]
        · push Not at hu
          have huR : u / R ∉ Iic (0 : ℝ) := by simp; exact div_pos hu hR
          have hu' : u ∉ Iic (0 : ℝ) := by simp; linarith
          simp [Set.indicator_of_notMem hu', Set.indicator_of_notMem huR]
      rw [hsub, Measure.integral_comp_div (g := (Iic (0 : ℝ)).indicator K') (a := R),
          smul_eq_mul, abs_of_pos hR, MeasureTheory.integral_indicator measurableSet_Iic]
    rw [hscale, unit_kernel_integral_Iic_deriv hK]
    field_simp [hR.ne']
  have hneg_int : ∫ u, min (rescaledKernelDeriv K' R u) 0 = -(K 0 / R) := by
    have hsum : ∫ u, (max (rescaledKernelDeriv K' R u) 0 + min (rescaledKernelDeriv K' R u) 0) =
        ∫ u, rescaledKernelDeriv K' R u := by
      congr 1; funext u; linarith [max_add_min (rescaledKernelDeriv K' R u) 0]
    have hzero : ∫ u, rescaledKernelDeriv K' R u = 0 := by
      have hodd : ∀ u, rescaledKernelDeriv K' R (-u) = -rescaledKernelDeriv K' R u := fun u => by
        unfold rescaledKernelDeriv
        rw [neg_div, unit_kernel_deriv_odd hK (u / R)]; ring
      have h : ∫ u, rescaledKernelDeriv K' R (-u) = ∫ u, rescaledKernelDeriv K' R u := by
        simpa using Measure.integral_comp_mul_left (g := rescaledKernelDeriv K' R) (-1 : ℝ)
      simp_rw [hodd, MeasureTheory.integral_neg] at h
      linarith
    have hint_max : Integrable (fun u => max (rescaledKernelDeriv K' R u) 0) volume :=
      (integrable_rescaledKernelDeriv hK hR).pos_part
    have hint_min : Integrable (fun u => min (rescaledKernelDeriv K' R u) 0) volume := by
      have heq : (fun u => min (rescaledKernelDeriv K' R u) 0) =
          fun u => rescaledKernelDeriv K' R u - max (rescaledKernelDeriv K' R u) 0 := by
        funext u; linarith [max_add_min (rescaledKernelDeriv K' R u) 0]
      rw [heq]; exact (integrable_rescaledKernelDeriv hK hR).sub hint_max
    rw [MeasureTheory.integral_add hint_max hint_min, hpos_int, hzero] at hsum
    linarith
  have hupper : ∫ s, rescaledKernelDeriv K' R (z - s) * b0 s ≤ (K 0 / R) * Bsat := by
    have hint_hi : Integrable (fun s => max (rescaledKernelDeriv K' R (z - s)) 0 * Bsat) volume :=
      ((integrable_rescaledKernelDeriv hK hR).pos_part.comp_sub_left z).mul_const Bsat
    have hle := MeasureTheory.integral_mono hmul_int hint_hi fun s => by
      by_cases hsign : 0 ≤ rescaledKernelDeriv K' R (z - s)
      · rw [max_eq_left hsign]
        exact mul_le_mul_of_nonneg_left (hb0_le s) hsign
      · push Not at hsign
        rw [max_eq_right hsign.le, zero_mul]
        exact mul_nonpos_of_nonpos_of_nonneg hsign.le (hb0_nonneg s)
    refine le_trans hle ?_
    rw [MeasureTheory.integral_mul_const,
        MeasureTheory.integral_sub_left_eq_self (f := fun u => max (rescaledKernelDeriv K' R u) 0),
        hpos_int]
  have hlower : -((K 0 / R) * Bsat) ≤ ∫ s, rescaledKernelDeriv K' R (z - s) * b0 s := by
    have hint_min : Integrable (fun u => min (rescaledKernelDeriv K' R u) 0) volume := by
      have heq : (fun u => min (rescaledKernelDeriv K' R u) 0) =
          fun u => rescaledKernelDeriv K' R u - max (rescaledKernelDeriv K' R u) 0 := by
        funext u; linarith [max_add_min (rescaledKernelDeriv K' R u) 0]
      rw [heq]
      exact (integrable_rescaledKernelDeriv hK hR).sub (integrable_rescaledKernelDeriv hK hR).pos_part
    have hint_lo : Integrable (fun s => min (rescaledKernelDeriv K' R (z - s)) 0 * Bsat) volume :=
      (hint_min.comp_sub_left z).mul_const Bsat
    have hle := MeasureTheory.integral_mono hint_lo hmul_int fun s => by
      by_cases hsign : rescaledKernelDeriv K' R (z - s) ≤ 0
      · rw [min_eq_left hsign]
        exact mul_le_mul_of_nonpos_left (hb0_le s) hsign
      · push Not at hsign
        rw [min_eq_right hsign.le, zero_mul]
        exact mul_nonneg hsign.le (hb0_nonneg s)
    refine le_trans ?_ hle
    rw [MeasureTheory.integral_mul_const,
        MeasureTheory.integral_sub_left_eq_self (f := fun u => min (rescaledKernelDeriv K' R u) 0),
        hneg_int]
    ring_nf; rfl
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Lemma 2.1(ii): Pointwise complex `2m`-pole amplitude and axial-gradient ceilings
(Eq. `eq:cm_env`): `‖c_m(z)‖ ≤ B_sat / R^{m-1}` and `‖c'_m(z)‖ ≤ (2 K_{m-1}(0) / R^m) B_sat`. -/
theorem lemma0_multipole_bounds
    {K K' : ℝ → ℝ} {bm : ℝ → ℂ} (hK : UnitMultipoleKernel K K')
    (m : ℕ) (hm : 1 ≤ m) {R Bsat : ℝ} (hR : 0 < R) (hBsat : 0 ≤ Bsat)
    (hbm_meas : AEStronglyMeasurable bm volume)
    (hbm_bound : ∀ s, ‖bm s‖ ≤ Bsat) (z : ℝ) :
    ‖((R ^ (m - 1))⁻¹ : ℂ) * complexConv (rescaledKernel K R) bm z‖ ≤ Bsat / R ^ (m - 1) ∧
    ‖((R ^ (m - 1))⁻¹ : ℂ) * complexConv (rescaledKernelDeriv K' R) bm z‖ ≤
      (2 * K 0 / R ^ m) * Bsat := by
  have hnorms := lemma0_rescaled_kernel_norms hK hR
  have hpref : ‖((R ^ (m - 1))⁻¹ : ℂ)‖ = (R ^ (m - 1))⁻¹ := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (pow_pos hR _))]
  constructor
  · rw [norm_mul, hpref, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_nonneg hR.le _))
    unfold complexConv
    have hK_int : Integrable (fun s => rescaledKernel K R (z - s)) volume :=
      (integrable_rescaledKernel hK hR).comp_sub_left z
    have hK_nn : ∀ s, 0 ≤ rescaledKernel K R (z - s) := fun s =>
      mul_nonneg (inv_nonneg.mpr hR.le) (hK.pos _).le
    have hmul_int : Integrable (fun s => (rescaledKernel K R (z - s) : ℂ) * bm s) volume := by
      refine (hK_int.mul_const Bsat).mono'
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hK_int.aestronglyMeasurable).mul hbm_meas) ?_
      filter_upwards with s
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hK_nn s)]
      exact mul_le_mul_of_nonneg_left (hbm_bound s) (hK_nn s)
    refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
    have hle : ∫ s, ‖(rescaledKernel K R (z - s) : ℂ) * bm s‖ ≤
        ∫ s, rescaledKernel K R (z - s) * Bsat := by
      refine MeasureTheory.integral_mono hmul_int.norm (hK_int.mul_const Bsat) fun s => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hK_nn s)]
      exact mul_le_mul_of_nonneg_left (hbm_bound s) (hK_nn s)
    refine le_trans hle ?_
    rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_sub_left_eq_self, hnorms.1, one_mul]
  · rw [norm_mul, hpref]
    unfold complexConv
    have hK'_int : Integrable (fun s => rescaledKernelDeriv K' R (z - s)) volume :=
      (integrable_rescaledKernelDeriv hK hR).comp_sub_left z
    have hmul_int : Integrable (fun s => (rescaledKernelDeriv K' R (z - s) : ℂ) * bm s) volume := by
      refine (hK'_int.abs.mul_const Bsat).mono'
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hK'_int.aestronglyMeasurable).mul hbm_meas) ?_
      filter_upwards with s
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hbm_bound s) (abs_nonneg _)
    have hle1 : ‖∫ s, (rescaledKernelDeriv K' R (z - s) : ℂ) * bm s‖ ≤ (2 * K 0 / R) * Bsat := by
      refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
      have hle := MeasureTheory.integral_mono hmul_int.norm (hK'_int.abs.mul_const Bsat) fun s => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hbm_bound s) (abs_nonneg _)
      refine le_trans hle ?_
      rw [MeasureTheory.integral_mul_const,
          MeasureTheory.integral_sub_left_eq_self (f := fun u => |rescaledKernelDeriv K' R u|),
          hnorms.2]
    have hpow_m : R ^ (m - 1) * R = R ^ m := by
      conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    refine le_trans (mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr (pow_nonneg hR.le _)))
      (le_of_eq ?_)
    rw [← hpow_m]
    field_simp [hR.ne']

/-- Lemma 2.1(iii), kernel factorization step. -/
theorem lemma0_harnack_kernel_from_factorization
    {K K' : ℝ → ℝ} {j1 : ℝ} (_hj1 : 0 < j1)
    {ψ : Measure ℝ} [IsProbabilityMeasure ψ]
    (hK_eq : ∀ u, K u = ∫ y, (j1 / 2) * Real.exp (-j1 * |u - y|) ∂ψ)
    (hK'_bound : ∀ u, |K' u| ≤ ∫ y, (j1 ^ 2 / 2) * Real.exp (-j1 * |u - y|) ∂ψ)
    (u : ℝ) :
    |K' u| ≤ j1 * K u := by
  have hfac : ∀ y : ℝ, (j1 ^ 2 / 2) * Real.exp (-j1 * |u - y|) =
      j1 * ((j1 / 2) * Real.exp (-j1 * |u - y|)) := by
    intro y; ring
  calc |K' u|
      ≤ ∫ y, (j1 ^ 2 / 2) * Real.exp (-j1 * |u - y|) ∂ψ := hK'_bound u
    _ = ∫ y, j1 * ((j1 / 2) * Real.exp (-j1 * |u - y|)) ∂ψ := by simp_rw [hfac]
    _ = j1 * ∫ y, (j1 / 2) * Real.exp (-j1 * |u - y|) ∂ψ := MeasureTheory.integral_const_mul _ _
    _ = j1 * K u := by rw [← hK_eq u]

/-- Lemma 2.1(iii): Sharp single-polarity Harnack log-derivative ceiling (Eq. `eq:harnack`). -/
theorem lemma0_harnack_bound
    {K K' b0 : ℝ → ℝ} (hK : UnitMultipoleKernel K K')
    {j1 R Bsat : ℝ} (hj1 : 0 < j1) (hR : 0 < R) (hBsat : 0 ≤ Bsat)
    (hKerHarnack : ∀ u, |K' u| ≤ j1 * K u)
    (hb0_meas : AEStronglyMeasurable b0 volume)
    (hb0_nonneg : ∀ s, 0 ≤ b0 s) (hb0_le : ∀ s, b0 s ≤ Bsat)
    {s0 : ℝ} (hb0_cont : ContinuousAt b0 s0) (hb0_pos : 0 < b0 s0) (z : ℝ) :
    0 < realConv (rescaledKernel K R) b0 z ∧
    |realConv (rescaledKernelDeriv K' R) b0 z / realConv (rescaledKernel K R) b0 z| ≤ j1 / R := by
  have hK_int : Integrable (fun s => rescaledKernel K R (z - s)) volume :=
    (integrable_rescaledKernel hK hR).comp_sub_left z
  have hK'_int : Integrable (fun s => rescaledKernelDeriv K' R (z - s)) volume :=
    (integrable_rescaledKernelDeriv hK hR).comp_sub_left z
  have hK_pos : ∀ s, 0 < rescaledKernel K R (z - s) := fun s =>
    mul_pos (inv_pos.mpr hR) (hK.pos _)
  have hB_int : Integrable (fun s => rescaledKernel K R (z - s) * b0 s) volume := by
    refine (hK_int.mul_const Bsat).mono' (hK_int.aestronglyMeasurable.mul hb0_meas) ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hK_pos s), abs_of_nonneg (hb0_nonneg s)]
    exact mul_le_mul_of_nonneg_left (hb0_le s) (hK_pos s).le
  have hB'_int : Integrable (fun s => rescaledKernelDeriv K' R (z - s) * b0 s) volume := by
    refine (hK'_int.abs.mul_const Bsat).mono' (hK'_int.aestronglyMeasurable.mul hb0_meas) ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb0_nonneg s)]
    exact mul_le_mul_of_nonneg_left (hb0_le s) (abs_nonneg _)
  have hB_pos : 0 < realConv (rescaledKernel K R) b0 z := by
    unfold realConv
    -- Find δ > 0 with b0 s ≥ b0 s0 / 2 and rescaledKernel K R (z - s) ≥ c0 > 0 on [s0 - δ, s0 + δ]
    have hK_cont : Continuous (fun s => rescaledKernel K R (z - s)) := by
      unfold rescaledKernel
      have hKc : Continuous K := continuous_iff_continuousAt.mpr fun u => (hK.hasDeriv u).continuousAt
      exact continuous_const.mul (hKc.comp ((continuous_const.sub continuous_id).div_const R))
    have hprod_cont : ContinuousAt (fun s => rescaledKernel K R (z - s) * b0 s) s0 :=
      (hK_cont.continuousAt).mul hb0_cont
    have hprod_pos : 0 < rescaledKernel K R (z - s0) * b0 s0 := mul_pos (hK_pos s0) hb0_pos
    set c := rescaledKernel K R (z - s0) * b0 s0 / 2
    have hc_pos : 0 < c := half_pos hprod_pos
    rcases Metric.continuousAt_iff.mp hprod_cont c hc_pos with ⟨δ, hδ_pos, hδ⟩
    have hsub : ∀ s ∈ Ioo (s0 - δ) (s0 + δ), c ≤ rescaledKernel K R (z - s) * b0 s := by
      intro s hs
      have hdist : dist s s0 < δ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
      have h := hδ hdist
      rw [Real.dist_eq, abs_lt] at h
      have hc_def : rescaledKernel K R (z - s0) * b0 s0 = 2 * c := by simp only [c]; ring
      linarith [h.1]
    have hset_le : ∫ s in Ioo (s0 - δ) (s0 + δ), rescaledKernel K R (z - s) * b0 s ≤
        ∫ s, rescaledKernel K R (z - s) * b0 s := by
      refine MeasureTheory.setIntegral_le_integral hB_int ?_
      filter_upwards with s
      exact mul_nonneg (hK_pos s).le (hb0_nonneg s)
    have hconst_le : ∫ _ in Ioo (s0 - δ) (s0 + δ), c ≤
        ∫ s in Ioo (s0 - δ) (s0 + δ), rescaledKernel K R (z - s) * b0 s := by
      refine MeasureTheory.setIntegral_mono_on (integrableOn_const (by simp))
        hB_int.integrableOn measurableSet_Ioo hsub
    have hval : ∫ _ in Ioo (s0 - δ) (s0 + δ), c = (2 * δ) * c := by
      rw [MeasureTheory.setIntegral_const, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith)]
      simp only [smul_eq_mul]
      ring
    have hpos2 : 0 < (2 * δ) * c := by positivity
    linarith
  refine ⟨hB_pos, ?_⟩
  rw [abs_div, abs_of_pos hB_pos, div_le_iff₀ hB_pos]
  unfold realConv
  refine le_trans (by simpa only [Real.norm_eq_abs] using
    MeasureTheory.norm_integral_le_integral_norm (fun s => rescaledKernelDeriv K' R (z - s) * b0 s)) ?_
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_mono hB'_int.norm (hB_int.const_mul (j1 / R)) fun s => ?_
  rw [abs_mul, abs_of_nonneg (hb0_nonneg s)]
  have hk_harn : |rescaledKernelDeriv K' R (z - s)| ≤ (j1 / R) * rescaledKernel K R (z - s) := by
    unfold rescaledKernelDeriv rescaledKernel
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h := hKerHarnack ((z - s) / R)
    have hmul := mul_le_mul_of_nonneg_left h (sq_nonneg R⁻¹)
    refine le_trans hmul (le_of_eq ?_)
    ring
  have := mul_le_mul_of_nonneg_right hk_harn (hb0_nonneg s)
  linarith

/-- Lemma 2.1(iv), `m = 0` Bessel multiplier lower bound. -/
theorem lemma0_bessel_m0_multiplier
    {x I0 I1 : ℝ} (hx : 0 ≤ x)
    (hI0 : 1 + x ^ 2 / 4 ≤ I0) (hI1 : x / 2 ≤ I1) :
    1 + (3 / 4 : ℝ) * x ^ 2 ≤ I0 ^ 2 + I1 ^ 2 := by
  have h0 : (1 + x ^ 2 / 4) ^ 2 ≤ I0 ^ 2 := by nlinarith
  have h1 : (x / 2) ^ 2 ≤ I1 ^ 2 := by nlinarith
  nlinarith

/-- Lemma 2.1(iv), `m = 0` bore-energy disk integral. -/
theorem lemma0_bore_energy_m0_disk (R k : ℝ) :
    ∫ r in (0 : ℝ)..R, 2 * Real.pi * r * (1 + (3 / 4 : ℝ) * k ^ 2 * r ^ 2) =
      Real.pi * R ^ 2 * (1 + (3 / 8 : ℝ) * k ^ 2 * R ^ 2) := by
  have hF : ∀ r ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt (fun t => Real.pi * t ^ 2 + (3 / 8 : ℝ) * Real.pi * k ^ 2 * t ^ 4)
        (2 * Real.pi * r * (1 + (3 / 4 : ℝ) * k ^ 2 * r ^ 2)) r := by
    intro r _
    have h1 := (hasDerivAt_pow 2 r).const_mul Real.pi
    have h2 := (hasDerivAt_pow 4 r).const_mul ((3 / 8 : ℝ) * Real.pi * k ^ 2)
    convert h1.add h2 using 1
    ring
  have hc : Continuous (fun r : ℝ => 2 * Real.pi * r * (1 + (3 / 4 : ℝ) * k ^ 2 * r ^ 2)) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable 0 R)]
  ring

/-- Lemma 2.1(iv), `m ≥ 2` Bessel multiplier lower bound (Step 6). -/
theorem lemma0_bessel_Fm_lower_bound
    (m : ℕ) (hm : 2 ≤ m) {x Im Im' : ℝ} (hx : 0 < x)
    (hIm : (x ^ m / (2 ^ m * (Nat.factorial m : ℝ))) * (1 + x ^ 2 / (4 * ((m : ℝ) + 1))) ≤ Im)
    (hIm' : (x ^ (m - 1) / (2 ^ m * (Nat.factorial (m - 1) : ℝ))) *
      (1 + ((m : ℝ) + 2) * x ^ 2 / (4 * (m : ℝ) * ((m : ℝ) + 1))) ≤ Im') :
    1 + ((m : ℝ) + 1) / (2 * (m : ℝ) ^ 2) * x ^ 2 ≤ besselFm m x Im Im' := by
  unfold besselFm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hfac1_pos : (0 : ℝ) < (Nat.factorial (m - 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (m - 1)
  have hfac_rel : (Nat.factorial m : ℝ) = (m : ℝ) * (Nat.factorial (m - 1) : ℝ) := by
    have hnat : Nat.factorial m = m * Nat.factorial (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.factorial_succ]
      congr 1; omega
    exact_mod_cast hnat
  have hxpow_rel : x ^ m = x ^ (m - 1) * x := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  have h1 : 1 + ((m : ℝ) + 2) * x ^ 2 / (4 * (m : ℝ) * ((m : ℝ) + 1)) ≤
      (2 ^ m * (Nat.factorial (m - 1) : ℝ) / x ^ (m - 1)) * Im' := by
    have hmul := mul_le_mul_of_nonneg_left hIm' (by positivity : 0 ≤ 2 ^ m * (Nat.factorial (m - 1) : ℝ) / x ^ (m - 1))
    refine le_trans (le_of_eq ?_) hmul
    field_simp [(pow_pos hx (m - 1)).ne', hfac1_pos.ne']
  have h2 : 1 + x ^ 2 / (4 * ((m : ℝ) + 1)) ≤
      (2 ^ m * (Nat.factorial m : ℝ) / x ^ m) * Im := by
    have hmul := mul_le_mul_of_nonneg_left hIm (by positivity : 0 ≤ 2 ^ m * (Nat.factorial m : ℝ) / x ^ m)
    refine le_trans (le_of_eq ?_) hmul
    field_simp [(pow_pos hx m).ne', hfac_pos.ne']
  have h3 : x / (m : ℝ) ≤ (2 ^ m * (Nat.factorial (m - 1) : ℝ) / x ^ (m - 1)) * Im := by
    have hIm_le : x ^ m / (2 ^ m * (Nat.factorial m : ℝ)) ≤ Im := by
      have hnn : 0 ≤ x ^ 2 / (4 * ((m : ℝ) + 1)) := by positivity
      have h1le : 1 ≤ 1 + x ^ 2 / (4 * ((m : ℝ) + 1)) := by linarith
      have h0le : 0 ≤ x ^ m / (2 ^ m * (Nat.factorial m : ℝ)) := by positivity
      exact le_trans (by simpa using mul_le_mul_of_nonneg_left h1le h0le) hIm
    have hmul := mul_le_mul_of_nonneg_left hIm_le
      (by positivity : 0 ≤ 2 ^ m * (Nat.factorial (m - 1) : ℝ) / x ^ (m - 1))
    refine le_trans (le_of_eq ?_) hmul
    rw [hxpow_rel, hfac_rel]
    field_simp [(pow_pos hx (m - 1)).ne', hfac1_pos.ne', hm_pos.ne']
  have hsq1 : (1 + ((m : ℝ) + 2) * x ^ 2 / (4 * (m : ℝ) * ((m : ℝ) + 1))) ^ 2 ≤
      ((2 ^ m * (Nat.factorial (m - 1) : ℝ) / x ^ (m - 1)) * Im') ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have hsq2 : (1 + x ^ 2 / (4 * ((m : ℝ) + 1))) ^ 2 ≤
      ((2 ^ m * (Nat.factorial m : ℝ) / x ^ m) * Im) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  have hsq3 : (x / (m : ℝ)) ^ 2 ≤
      ((2 ^ m * (Nat.factorial (m - 1) : ℝ) / x ^ (m - 1)) * Im) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h3 2
  have halg : 1 + ((m : ℝ) + 1) / (2 * (m : ℝ) ^ 2) * x ^ 2 ≤
      (1 / 2 : ℝ) * ((1 + ((m : ℝ) + 2) * x ^ 2 / (4 * (m : ℝ) * ((m : ℝ) + 1))) ^ 2 +
        (1 + x ^ 2 / (4 * ((m : ℝ) + 1))) ^ 2 + (x / (m : ℝ)) ^ 2) := by
    have hdiff : (1 / 2 : ℝ) * ((1 + ((m : ℝ) + 2) * x ^ 2 / (4 * (m : ℝ) * ((m : ℝ) + 1))) ^ 2 +
        (1 + x ^ 2 / (4 * ((m : ℝ) + 1))) ^ 2 + (x / (m : ℝ)) ^ 2) -
        (1 + ((m : ℝ) + 1) / (2 * (m : ℝ) ^ 2) * x ^ 2) =
        (1 / 2 : ℝ) * ((((m : ℝ) + 2) * x ^ 2 / (4 * (m : ℝ) * ((m : ℝ) + 1))) ^ 2 +
          (x ^ 2 / (4 * ((m : ℝ) + 1))) ^ 2) := by
      field_simp [hm_pos.ne', hm1_pos.ne']
      ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * ((((m : ℝ) + 2) * x ^ 2 / (4 * (m : ℝ) * ((m : ℝ) + 1))) ^ 2 +
        (x ^ 2 / (4 * ((m : ℝ) + 1))) ^ 2) := by positivity
    linarith
  linarith

/-- Lemma 2.1(iv), `m ≥ 2` disk integral. -/
theorem lemma0_bore_energy_mult_disk (m : ℕ) (hm : 1 ≤ m) (R : ℝ) :
    ∫ r in (0 : ℝ)..R, 2 * Real.pi * r * r ^ (2 * m - 2) =
      Real.pi * R ^ (2 * m) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hpow : ∀ r : ℝ, 2 * Real.pi * r * r ^ (2 * m - 2) = 2 * Real.pi * r ^ (2 * m - 1) := by
    intro r
    have he : 2 * m - 1 = (2 * m - 2) + 1 := by omega
    rw [he, pow_succ]
    ring
  simp_rw [hpow]
  have hF : ∀ r ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt (fun t => Real.pi / (m : ℝ) * t ^ (2 * m)) (2 * Real.pi * r ^ (2 * m - 1)) r := by
    intro r _
    have h1 := (hasDerivAt_pow (2 * m) r).const_mul (Real.pi / (m : ℝ))
    convert h1 using 1
    push_cast
    field_simp [hm_pos.ne']
  have hc : Continuous (fun r : ℝ => 2 * Real.pi * r ^ (2 * m - 1)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable 0 R)]
  have h2m : 2 * m ≠ 0 := by omega
  simp [zero_pow h2m]
  ring

private lemma finset_sum_integrable {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun k => ∑ i ∈ s, f i k) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun k => ∑ i ∈ insert a s, f i k) = fun k => f a k + ∑ i ∈ s, f i k := by
      funext k; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma finset_sum_integral {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    ∫ k, (∑ i ∈ s, f i k) = ∑ i ∈ s, ∫ k, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun k => ∑ i ∈ insert a s, f i k) = fun k => f a k + ∑ i ∈ s, f i k := by
      funext k; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha,
        MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
          (finset_sum_integrable s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Lemma 2.1(iv): Parseval wall-coercivity and bore-energy coercivity (Eqs. `eq:parseval_wall`
and `eq:bore_energy`), deriving both polynomial coercivity bounds directly from the Watson
modified-Bessel power-series lower bounds on `I₀, I₁, I_m, I'_m`. -/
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
        ∑ m ∈ Finset.Icc 2 M, (R ^ (2 * m - 2) / (m : ℝ)) * intCm2 m ≤ boreEnergy) := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hR_mem : R ∈ Icc (0 : ℝ) R := right_mem_Icc.mpr hR.le
  have hR_ioc : R ∈ Ioc (0 : ℝ) R := right_mem_Ioc.mpr hR
  constructor
  · -- Wall coercivity
    have hlow_int : Integrable (fun k =>
        (BhatSq k + (3 / 4 : ℝ) * R ^ 2 * (k ^ 2 * BhatSq k)) +
        ∑ m ∈ Finset.Icc 2 M,
          (R ^ (2 * m - 2) * CmHatSq m k +
            ((m : ℝ) + 1) / (2 * (m : ℝ) ^ 2) * R ^ (2 * m) * (k ^ 2 * CmHatSq m k))) volume := by
      refine (hBhat_int.add (hBhat_k2_int.const_mul _)).add ?_
      exact finset_sum_integrable _ _ fun m hm =>
        ((hCm_int m hm).const_mul _).add ((hCm_k2_int m hm).const_mul _)
    have hmono : ∫ k,
        ((BhatSq k + (3 / 4 : ℝ) * R ^ 2 * (k ^ 2 * BhatSq k)) +
         ∑ m ∈ Finset.Icc 2 M,
           (R ^ (2 * m - 2) * CmHatSq m k +
             ((m : ℝ) + 1) / (2 * (m : ℝ) ^ 2) * R ^ (2 * m) * (k ^ 2 * CmHatSq m k))) ≤
        ∫ k,
          ((I0 k R ^ 2 + I1 k R ^ 2) * BhatSq k +
           ∑ m ∈ Finset.Icc 2 M, R ^ (2 * m - 2) * besselFm m (|k| * R) (Im m k R) (Im' m k R) *
             CmHatSq m k) := by
      refine MeasureTheory.integral_mono_ae hlow_int hWall_int ?_
      have hae : ∀ᵐ k : ℝ ∂volume, k ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [hae] with k hk
      have h0 : BhatSq k + (3 / 4 : ℝ) * R ^ 2 * (k ^ 2 * BhatSq k) ≤
          (I0 k R ^ 2 + I1 k R ^ 2) * BhatSq k := by
        have hm0 := lemma0_bessel_m0_multiplier (mul_nonneg (abs_nonneg k) hR.le) (hI0 k R hR_mem) (hI1 k R hR_mem)
        have hsq : (|k| * R) ^ 2 = k ^ 2 * R ^ 2 := by rw [mul_pow, sq_abs]
        rw [hsq] at hm0
        have := mul_le_mul_of_nonneg_right hm0 (hBhat_nn k)
        linarith
      have hsum : ∑ m ∈ Finset.Icc 2 M,
            (R ^ (2 * m - 2) * CmHatSq m k +
              ((m : ℝ) + 1) / (2 * (m : ℝ) ^ 2) * R ^ (2 * m) * (k ^ 2 * CmHatSq m k)) ≤
          ∑ m ∈ Finset.Icc 2 M, R ^ (2 * m - 2) * besselFm m (|k| * R) (Im m k R) (Im' m k R) *
            CmHatSq m k := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
        have hx_pos : 0 < |k| * R := mul_pos (abs_pos.mpr hk) hR
        have hFm := lemma0_bessel_Fm_lower_bound m hm2 hx_pos (hIm m hm k R hR_ioc hk) (hIm' m hm k R hR_ioc hk)
        have hsq : (|k| * R) ^ 2 = k ^ 2 * R ^ 2 := by rw [mul_pow, sq_abs]
        rw [hsq] at hFm
        have hRpow : R ^ (2 * m - 2) * R ^ 2 = R ^ (2 * m) := by
          rw [← pow_add]; congr 1; omega
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hFm (pow_nonneg hR.le (2 * m - 2))) (hCmHat_nn m k)
        refine le_trans (le_of_eq ?_) hmul
        rw [← hRpow]; ring
      linarith
    have hsplit_lhs :
        (1 / (2 * Real.pi)) * ∫ k,
          ((BhatSq k + (3 / 4 : ℝ) * R ^ 2 * (k ^ 2 * BhatSq k)) +
           ∑ m ∈ Finset.Icc 2 M,
             (R ^ (2 * m - 2) * CmHatSq m k +
               ((m : ℝ) + 1) / (2 * (m : ℝ) ^ 2) * R ^ (2 * m) * (k ^ 2 * CmHatSq m k))) =
        ((1 / (2 * Real.pi)) * ∫ k, BhatSq k) +
          (3 / 4 : ℝ) * R ^ 2 * ((1 / (2 * Real.pi)) * ∫ k, k ^ 2 * BhatSq k) +
          ∑ m ∈ Finset.Icc 2 M,
            (R ^ (2 * m - 2) * ((1 / (2 * Real.pi)) * ∫ k, CmHatSq m k) +
              ((m : ℝ) + 1) / (2 * (m : ℝ) ^ 2) * R ^ (2 * m) *
                ((1 / (2 * Real.pi)) * ∫ k, k ^ 2 * CmHatSq m k)) := by
      have h1 := MeasureTheory.integral_add
        (hBhat_int.add (hBhat_k2_int.const_mul ((3 / 4 : ℝ) * R ^ 2)))
        (finset_sum_integrable (Finset.Icc 2 M)
          (fun m k => R ^ (2 * m - 2) * CmHatSq m k +
            ((m : ℝ) + 1) / (2 * (m : ℝ) ^ 2) * R ^ (2 * m) * (k ^ 2 * CmHatSq m k))
          fun m hm => ((hCm_int m hm).const_mul (R ^ (2 * m - 2))).add
            ((hCm_k2_int m hm).const_mul (((m : ℝ) + 1) / (2 * (m : ℝ) ^ 2) * R ^ (2 * m))))
      simp only [Pi.add_apply] at h1
      rw [h1, MeasureTheory.integral_add hBhat_int (hBhat_k2_int.const_mul ((3 / 4 : ℝ) * R ^ 2)),
          MeasureTheory.integral_const_mul,
          finset_sum_integral (Finset.Icc 2 M)
            (fun m k => R ^ (2 * m - 2) * CmHatSq m k +
              ((m : ℝ) + 1) / (2 * (m : ℝ) ^ 2) * R ^ (2 * m) * (k ^ 2 * CmHatSq m k))
            fun m hm => ((hCm_int m hm).const_mul (R ^ (2 * m - 2))).add
              ((hCm_k2_int m hm).const_mul (((m : ℝ) + 1) / (2 * (m : ℝ) ^ 2) * R ^ (2 * m)))]
      have hterm : ∀ m ∈ Finset.Icc 2 M,
          ∫ k, (R ^ (2 * m - 2) * CmHatSq m k +
            ((m : ℝ) + 1) / (2 * (m : ℝ) ^ 2) * R ^ (2 * m) * (k ^ 2 * CmHatSq m k)) =
          R ^ (2 * m - 2) * (∫ k, CmHatSq m k) +
            ((m : ℝ) + 1) / (2 * (m : ℝ) ^ 2) * R ^ (2 * m) * (∫ k, k ^ 2 * CmHatSq m k) := by
        intro m hm
        rw [MeasureTheory.integral_add ((hCm_int m hm).const_mul _) ((hCm_k2_int m hm).const_mul _),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      rw [Finset.sum_congr rfl hterm, mul_add, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun m _ => ?_; ring
    rw [← hsplit_lhs]
    exact le_trans (mul_le_mul_of_nonneg_left hmono (by positivity)) hWall_plancherel
  · -- Bore energy coercivity: derive polynomial disk lower bounds from Bessel integrands!
    have hm0_le : Real.pi * R ^ 2 * ((∫ k, BhatSq k) + (3 / 8 : ℝ) * R ^ 2 * (∫ k, k ^ 2 * BhatSq k)) ≤
        ∫ k, (∫ r in (0 : ℝ)..R, 2 * Real.pi * r * (I0 k r ^ 2 + I1 k r ^ 2)) * BhatSq k := by
      have hm0_eq : ∫ k, (∫ r in (0 : ℝ)..R, 2 * Real.pi * r * (1 + (3 / 4 : ℝ) * k ^ 2 * r ^ 2)) * BhatSq k =
          Real.pi * R ^ 2 * ((∫ k, BhatSq k) + (3 / 8 : ℝ) * R ^ 2 * (∫ k, k ^ 2 * BhatSq k)) := by
        simp_rw [lemma0_bore_energy_m0_disk]
        have hrew : (fun k => Real.pi * R ^ 2 * (1 + (3 / 8 : ℝ) * k ^ 2 * R ^ 2) * BhatSq k) =
            fun k => (Real.pi * R ^ 2) * (BhatSq k + (3 / 8 : ℝ) * R ^ 2 * (k ^ 2 * BhatSq k)) := by
          funext k; ring
        rw [hrew, MeasureTheory.integral_const_mul,
            MeasureTheory.integral_add hBhat_int (hBhat_k2_int.const_mul _),
            MeasureTheory.integral_const_mul]
      rw [← hm0_eq]
      have hlow0_int : Integrable
          (fun k => (∫ r in (0 : ℝ)..R, 2 * Real.pi * r * (1 + (3 / 4 : ℝ) * k ^ 2 * r ^ 2)) * BhatSq k) volume := by
        simp_rw [lemma0_bore_energy_m0_disk]
        have hrew : (fun k => Real.pi * R ^ 2 * (1 + (3 / 8 : ℝ) * k ^ 2 * R ^ 2) * BhatSq k) =
            fun k => (Real.pi * R ^ 2) * (BhatSq k + (3 / 8 : ℝ) * R ^ 2 * (k ^ 2 * BhatSq k)) := by
          funext k; ring
        rw [hrew]
        exact (hBhat_int.add (hBhat_k2_int.const_mul _)).const_mul _
      refine MeasureTheory.integral_mono hlow0_int hBore_k0_int fun k => ?_
      refine mul_le_mul_of_nonneg_right ?_ (hBhat_nn k)
      refine intervalIntegral.integral_mono_on hR.le
        ((by fun_prop : Continuous fun r : ℝ => 2 * Real.pi * r * (1 + (3 / 4 : ℝ) * k ^ 2 * r ^ 2)).intervalIntegrable 0 R)
        (hBore_r0_int k) fun r hr => ?_
      have hI := lemma0_bessel_m0_multiplier (mul_nonneg (abs_nonneg k) hr.1) (hI0 k r hr) (hI1 k r hr)
      have hsq : (|k| * r) ^ 2 = k ^ 2 * r ^ 2 := by rw [mul_pow, sq_abs]
      rw [hsq] at hI
      have hI' : 1 + (3 / 4 : ℝ) * k ^ 2 * r ^ 2 ≤ I0 k r ^ 2 + I1 k r ^ 2 := by linarith
      exact mul_le_mul_of_nonneg_left hI' (mul_nonneg (mul_nonneg two_pos.le hpi.le) hr.1)
    have hm_le : ∀ m ∈ Finset.Icc 2 M,
        Real.pi * R ^ 2 * (R ^ (2 * m - 2) / (m : ℝ)) * (∫ k, CmHatSq m k) ≤
        ∫ k, (∫ r in (0 : ℝ)..R, 2 * Real.pi * r * r ^ (2 * m - 2) *
          besselFm m (|k| * r) (Im m k r) (Im' m k r)) * CmHatSq m k := by
      intro m hm
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm1 : 1 ≤ m := by omega
      have hm_eq : ∫ k, (∫ r in (0 : ℝ)..R, 2 * Real.pi * r * r ^ (2 * m - 2)) * CmHatSq m k =
          Real.pi * R ^ 2 * (R ^ (2 * m - 2) / (m : ℝ)) * ∫ k, CmHatSq m k := by
        simp_rw [lemma0_bore_energy_mult_disk m hm1 R]
        rw [MeasureTheory.integral_const_mul]
        have hRpow : R ^ 2 * R ^ (2 * m - 2) = R ^ (2 * m) := by rw [← pow_add]; congr 1; omega
        rw [← hRpow]; ring
      rw [← hm_eq]
      have hlowm_int : Integrable
          (fun k => (∫ r in (0 : ℝ)..R, 2 * Real.pi * r * r ^ (2 * m - 2)) * CmHatSq m k) volume := by
        simp_rw [lemma0_bore_energy_mult_disk m hm1 R]
        exact (hCm_int m hm).const_mul _
      refine MeasureTheory.integral_mono_ae hlowm_int (hBore_km_int m hm) ?_
      have hae : ∀ᵐ k : ℝ ∂volume, k ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hae] with k hk
      refine mul_le_mul_of_nonneg_right ?_ (hCmHat_nn m k)
      refine intervalIntegral.integral_mono_ae_restrict hR.le
        ((by fun_prop : Continuous fun r : ℝ => 2 * Real.pi * r * r ^ (2 * m - 2)).intervalIntegrable 0 R)
        (hBore_rm_int m hm k) ?_
      have hIcc_ae : ∀ᵐ r : ℝ ∂volume.restrict (Icc 0 R), r ∈ Icc 0 R := ae_restrict_mem measurableSet_Icc
      have hne0_ae : ∀ᵐ r : ℝ ∂volume.restrict (Icc 0 R), r ≠ 0 :=
        ae_restrict_of_ae (by rw [ae_iff]; simp)
      filter_upwards [hIcc_ae, hne0_ae] with r hr_icc hr0
      have hr : r ∈ Ioc 0 R := ⟨lt_of_le_of_ne hr_icc.1 (Ne.symm hr0), hr_icc.2⟩
      have hx : 0 < |k| * r := mul_pos (abs_pos.mpr hk) hr.1
      have hFm := lemma0_bessel_Fm_lower_bound m hm2 hx (hIm m hm k r hr hk) (hIm' m hm k r hr hk)
      have hFm1 : 1 ≤ besselFm m (|k| * r) (Im m k r) (Im' m k r) := by
        have hnn : 0 ≤ ((m : ℝ) + 1) / (2 * (m : ℝ) ^ 2) * (|k| * r) ^ 2 := by positivity
        linarith
      have hpref_nn : 0 ≤ 2 * Real.pi * r * r ^ (2 * m - 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hpi.le) hr.1.le) (pow_nonneg hr.1.le _)
      nlinarith
    have hsum_le :
        Real.pi * R ^ 2 * ((∫ k, BhatSq k) + (3 / 8 : ℝ) * R ^ 2 * (∫ k, k ^ 2 * BhatSq k)) +
        ∑ m ∈ Finset.Icc 2 M, Real.pi * R ^ 2 * (R ^ (2 * m - 2) / (m : ℝ)) * (∫ k, CmHatSq m k) ≤
        (∫ k, (∫ r in (0 : ℝ)..R, 2 * Real.pi * r * (I0 k r ^ 2 + I1 k r ^ 2)) * BhatSq k) +
        ∑ m ∈ Finset.Icc 2 M, ∫ k, (∫ r in (0 : ℝ)..R, 2 * Real.pi * r * r ^ (2 * m - 2) *
          besselFm m (|k| * r) (Im m k r) (Im' m k r)) * CmHatSq m k :=
      add_le_add hm0_le (Finset.sum_le_sum hm_le)
    have hscaled := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (2 * mu0) * (1 / (2 * Real.pi)))
    refine le_trans (le_of_eq ?_) (le_trans hscaled hBore_plancherel)
    rw [mul_add (1 / (2 * mu0) * (1 / (2 * Real.pi))), Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun m _ => ?_; ring

end ChargedParticleOptics
