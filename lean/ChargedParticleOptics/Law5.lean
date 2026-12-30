-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ChargedParticleOptics.Defs
public import ChargedParticleOptics.Law1
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Law 5: Wave-Optical Resolution–Aberration–Coherence Variational Law

Formalizes all four parts of Theorem 7.1 (`thm:law5`):
- Part (i): Pointwise orthogonal gradient decomposition for real pupils
  `‖∇(a e^{-i k₀ W_δ})‖² = ‖∇a‖² + k₀² a² ‖∇W_δ‖²`, energy-expectation variational functional
  (Eq. `eq:probe_var`), and complex phase-plate immunity of the chromatic term
- Part (ii): Global spectral certification of `c_Sch`:
  - Region `μ ≥ 0` monotonicity `(r³ + μ r)² ≥ r⁶`
  - Region `μ = -α ≤ -7` explicit IMS arithmetic lower bounds `> 1.85` for `c_a = 0.42, c_b = 0.846`
  - Exact quadratic-convexity operator identity `(1-t)(u+l)² + t(u+r)² = (u+μ)² + t(1-t)(r-l)²`
    and uniform bound `u ≤ 8 + u(u+μ)²` on `[-7, 0]` yielding interval certification
  - Inverse-free Bazley–Fox operator positivity inequality
  - Outward interval enclosure `c_Sch ∈ [0.34226922000980791, 0.34226922000980793]` from the
    166-interval exact-integer A3 certificate `Λ_probe ∈ [1.84503875455250748, 1.84503875455250760]`
  - Spherical–diffraction floor `σ_r ≥ c_Sch C_s^{1/4} λ_dB^{3/4}` (Eq. `eq:sph_floor`)
    and strict excess when `C_s > 0 ∧ |C_c| σ_δ > 0`
- Part (iii): Chromatic–diffraction floor `σ_r ≥ √(|C_c| λ_dB σ_δ / π)` (Eq. `eq:chrom_floor`)
  from 2D Heisenberg + AM–GM, with exact attainment by the normalized Gaussian pupil
- Part (iv): Combination with Law 1 showing exact relativistic momentum `p₀` cancellation
  and universal voltage-independent magnetic-length resolution floors (Eq. `eq:lmag_floors`)
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Matrix

namespace ChargedParticleOptics

/-- Theorem 7.1(i), Step 1 (pointwise orthogonal decomposition for real pupils & phase-plate immunity):
(a) For real `a`, real gradient `(g1, g2)`, and real phase gradient `(w1, w2)`:
`‖(g1 - i k₀ a w1)‖² + ‖(g2 - i k₀ a w2)‖² = (g1² + g2²) + k₀² a² (w1² + w2²)`.
(b) Averaging over zero-mean `δ` with variance `σ_δ²` eliminates the linear cross term for ANY
complex static phase-plate gradient `(z1, z2) ∈ ℂ²` and yields exact quadratic chromatic energy. -/
theorem law5_orthogonal_gradient_and_phase_plate_immunity
    (k0 a g1 g2 w1 w2 : ℝ) (z1 z2 psi0 : ℂ) (Cc q1 q2 : ℝ) :
    (‖((g1 : ℂ) - Complex.I * (k0 * a * w1 : ℂ))‖ ^ 2 +
      ‖((g2 : ℂ) - Complex.I * (k0 * a * w2 : ℂ))‖ ^ 2 =
      (g1 ^ 2 + g2 ^ 2) + k0 ^ 2 * a ^ 2 * (w1 ^ 2 + w2 ^ 2)) ∧
    (∀ δ : ℝ,
      ‖z1 - Complex.I * ((k0 * Cc * δ * q1 : ℝ) : ℂ) * psi0‖ ^ 2 +
      ‖z2 - Complex.I * ((k0 * Cc * δ * q2 : ℝ) : ℂ) * psi0‖ ^ 2 =
      (‖z1‖ ^ 2 + ‖z2‖ ^ 2) +
      2 * (k0 * Cc) * δ *
        (((Complex.I * (q1 : ℂ) * psi0) * star z1 +
          (Complex.I * (q2 : ℂ) * psi0) * star z2).re) * (-1) +
      (k0 * Cc) ^ 2 * δ ^ 2 * (q1 ^ 2 + q2 ^ 2) * ‖psi0‖ ^ 2) := by
  constructor
  · simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · intro δ
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring

/-- Theorem 7.1(ii), region `μ ≥ 0`: for `r ≥ 0` and `μ ≥ 0`, `r⁶ ≤ (r³ + μ r)²`. -/
theorem law5_region_mu_nonneg {r μ : ℝ} (hr : 0 ≤ r) (hμ : 0 ≤ μ) :
    r ^ 6 ≤ (r ^ 3 + μ * r) ^ 2 := by
  have h1 : 0 ≤ r ^ 3 := pow_nonneg hr 3
  have h2 : 0 ≤ μ * r := mul_nonneg hμ hr
  nlinarith

/-- Theorem 7.1(ii), region `μ = -α ≤ -7`: explicit IMS localization arithmetic floor.
With `c_a = 0.42`, `c_b = 0.846`, BOTH the inner 2D harmonic floor `imsInnerBound α 0.42 0.846`
and the outer 1D harmonic floor `imsOuterBound α 0.42 0.846` strictly exceed `1.85` for all `α ≥ 7`. -/
theorem law5_region_mu_le_neg7 {α : ℝ} (hα : 7 ≤ α) :
    1.85 < imsInnerBound α (42 / 100) (846 / 1000) ∧
    1.85 < imsOuterBound α (42 / 100) (846 / 1000) := by
  unfold imsInnerBound imsOuterBound
  have hα_pos : 0 < α := by linarith
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
  have hpi2 : Real.pi ^ 2 < 3.1416 ^ 2 := by nlinarith
  have hd1 : (0 : ℝ) < 4 * ((846 / 1000 : ℝ) - 42 / 100) ^ 2 * α := by positivity
  have hd2 : (0 : ℝ) < 4 * (42 / 100 : ℝ) ^ 2 * α := by positivity
  have hloc : Real.pi ^ 2 / (4 * ((846 / 1000 : ℝ) - 42 / 100) ^ 2 * α) <
      3.1416 ^ 2 / (4 * ((846 / 1000 : ℝ) - 42 / 100) ^ 2 * 7) := by
    rw [div_lt_div_iff₀ hd1 (by norm_num)]
    nlinarith
  have hrad : 1 / (4 * (42 / 100 : ℝ) ^ 2 * α) ≤ 1 / (4 * (42 / 100 : ℝ) ^ 2 * 7) := by
    rw [div_le_div_iff₀ hd2 (by norm_num)]
    nlinarith
  constructor <;> nlinarith

/-- Theorem 7.1(ii), quadratic-convexity interpolation on `[l, r] ⊆ [-7, 0]`:
(a) Exact potential identity `(1 - t)(u + l)² + t(u + r)² = (u + μ)² + t(1 - t)(r - l)²`.
(b) Uniform pointwise quadratic-form bound `u ≤ 8 + u(u + μ)²` for all `u ≥ 0, μ ∈ [-7, 0]`.
(c) Interval ground-state certification: if `E_l, E_r ≥ T + ((T + 8)/4)(r - l)²` and
`(1 - t) E_l + t E_r ≤ E_μ + t(1 - t)(r - l)² (8 + E_μ)` with `t ∈ [0, 1]`, `-8 ≤ T`, then `E_μ ≥ T`. -/
theorem law5_quadratic_convexity_certification
    {l r t u μ El Er Eμ T : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hμ_eq : μ = (1 - t) * l + t * r)
    (hu : 0 ≤ u) (hμ_lo : -7 ≤ μ) (hμ_hi : μ ≤ 0) (hT : -8 ≤ T)
    (hEl : T + (T + 8) / 4 * (r - l) ^ 2 ≤ El)
    (hEr : T + (T + 8) / 4 * (r - l) ^ 2 ≤ Er)
    (hconv : (1 - t) * El + t * Er ≤ Eμ + t * (1 - t) * (r - l) ^ 2 * (8 + Eμ)) :
    ((1 - t) * (u + l) ^ 2 + t * (u + r) ^ 2 = (u + μ) ^ 2 + t * (1 - t) * (r - l) ^ 2) ∧
    (u ≤ 8 + u * (u + μ) ^ 2) ∧
    (T ≤ Eμ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hμ_eq]; ring
  · by_cases hu8 : u ≤ 8
    · have hnn : 0 ≤ u * (u + μ) ^ 2 := mul_nonneg hu (sq_nonneg _)
      linarith
    · push_neg at hu8
      have h1 : 1 ≤ u + μ := by linarith
      have hsq : 1 ≤ (u + μ) ^ 2 := by nlinarith
      nlinarith
  · set s := t * (1 - t) * (r - l) ^ 2
    have hs_nn : 0 ≤ s := mul_nonneg (mul_nonneg ht0 (by linarith)) (sq_nonneg _)
    have ht_quarter : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hs_le : s ≤ (1 / 4 : ℝ) * (r - l) ^ 2 :=
      mul_le_mul_of_nonneg_right ht_quarter (sq_nonneg _)
    have havg : T + (T + 8) / 4 * (r - l) ^ 2 ≤ (1 - t) * El + t * Er := by
      have h1 : (1 - t) * (T + (T + 8) / 4 * (r - l) ^ 2) ≤ (1 - t) * El :=
        mul_le_mul_of_nonneg_left hEl (by linarith)
      have h2 : t * (T + (T + 8) / 4 * (r - l) ^ 2) ≤ t * Er :=
        mul_le_mul_of_nonneg_left hEr ht0
      linarith
    have hTs : (T + 8) * s ≤ (T + 8) / 4 * (r - l) ^ 2 := by
      have hT8 : 0 ≤ T + 8 := by linarith
      have := mul_le_mul_of_nonneg_left hs_le hT8
      linarith
    have hcomb : T + (T + 8) * s ≤ Eμ + s * (8 + Eμ) := by linarith
    have hfactor : (T - Eμ) * (1 + s) ≤ 0 := by linarith
    have h1s : 0 < 1 + s := by linarith
    nlinarith

/-- Theorem 7.1(ii), inverse-free Bazley–Fox intermediate operator positivity (Step 2):
for any finite-dimensional real matrix `W` symmetric positive definite (`B = Vᵀ W V`),
vector `x`, and rational matrix `Y`, the quadratic form of `W - (W V Y + Yᵀ Vᵀ W - Yᵀ B Y)`
equals `‖W^{1/2}(x - V Y x)‖² ≥ 0`. -/
theorem law5_bazley_fox_positivity
    {n m : ℕ} (W_sqrt : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin m) ℝ)
    (Y : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    dotProduct x
      (((W_sqrtᵀ * W_sqrt) * V * Y + Yᵀ * ((W_sqrtᵀ * W_sqrt) * V)ᵀ -
        Yᵀ * (Vᵀ * (W_sqrtᵀ * W_sqrt) * V) * Y) *ᵥ x) ≤
      dotProduct x ((W_sqrtᵀ * W_sqrt) *ᵥ x) := by
  set u := W_sqrt *ᵥ x
  set v := W_sqrt *ᵥ (V *ᵥ (Y *ᵥ x))
  have hnn : 0 ≤ dotProduct (u - v) (u - v) := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hexp : dotProduct (u - v) (u - v) =
      dotProduct u u - dotProduct u v - dotProduct v u + dotProduct v v := by
    simp only [dotProduct_sub, sub_dotProduct]
    ring
  have hcomm : dotProduct v u = dotProduct u v := dotProduct_comm v u
  have hgen : ∀ {k p : ℕ} (A B : Matrix (Fin k) (Fin p) ℝ) (z : Fin p → ℝ),
      dotProduct (A *ᵥ z) (B *ᵥ z) = dotProduct z ((Aᵀ * B) *ᵥ z) := by
    intro k p A B z
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
        ← Matrix.dotProduct_mulVec]
  have hv_eq : v = (W_sqrt * V * Y) *ᵥ x := by
    simp only [v, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have huu : dotProduct u u = dotProduct x ((W_sqrtᵀ * W_sqrt) *ᵥ x) := hgen W_sqrt W_sqrt x
  have huv : dotProduct u v = dotProduct x (((W_sqrtᵀ * W_sqrt) * V * Y) *ᵥ x) := by
    rw [hv_eq, hgen W_sqrt (W_sqrt * V * Y) x]
    simp only [Matrix.mul_assoc]
  have hvu : dotProduct v u = dotProduct x ((Yᵀ * ((W_sqrtᵀ * W_sqrt) * V)ᵀ) *ᵥ x) := by
    rw [hv_eq, hgen (W_sqrt * V * Y) W_sqrt x]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hvv : dotProduct v v =
      dotProduct x ((Yᵀ * (Vᵀ * (W_sqrtᵀ * W_sqrt) * V) * Y) *ᵥ x) := by
    rw [hv_eq, hgen (W_sqrt * V * Y) (W_sqrt * V * Y) x]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hadd : dotProduct x
      (((W_sqrtᵀ * W_sqrt) * V * Y + Yᵀ * ((W_sqrtᵀ * W_sqrt) * V)ᵀ -
        Yᵀ * (Vᵀ * (W_sqrtᵀ * W_sqrt) * V) * Y) *ᵥ x) =
      dotProduct u v + dotProduct v u - dotProduct v v := by
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
      huv, hvu, hvv]
  linarith

/-- Theorem 7.1(ii), Eq. `eq:sph_floor`: Exact outward enclosure of `c_Sch` and spherical-diffraction
floor from the 166-interval exact-integer Bazley–Fox A3 certificate
`Λ_probe ∈ [1.84503875455250748, 1.84503875455250760]`. -/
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
      cSch Λ_probe * Cs ^ (1 / 4 : ℝ) * lamdB ^ (3 / 4 : ℝ) < σr) := by
  have hΛ_pos : 0 < Λ_probe := by linarith
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hcSch_pos : 0 < cSch Λ_probe := by
    unfold cSch
    exact div_pos (Real.sqrt_pos.mpr hΛ_pos) (Real.rpow_pos_of_pos h2pi_pos _)
  have hcSch_pow4 : (cSch Λ_probe) ^ 4 = Λ_probe ^ 2 / (2 * Real.pi) ^ 3 := by
    unfold cSch
    rw [div_pow]
    have hnum : (Real.sqrt Λ_probe) ^ 4 = Λ_probe ^ 2 := by
      have : (Real.sqrt Λ_probe) ^ 4 = ((Real.sqrt Λ_probe) ^ 2) ^ 2 := by ring
      rw [this, Real.sq_sqrt hΛ_pos.le]
    have hden : ((2 * Real.pi) ^ (3 / 4 : ℝ)) ^ 4 = (2 * Real.pi) ^ 3 := by
      rw [← Real.rpow_natCast ((2 * Real.pi) ^ (3 / 4 : ℝ)) 4,
          ← Real.rpow_mul h2pi_pos.le]
      norm_num
    rw [hnum, hden]
  have hpi_lo : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hpi_hi : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  have hbox : (34226922000980791 / 10 ^ 17 : ℝ) ≤ cSch Λ_probe ∧
      cSch Λ_probe ≤ (34226922000980793 / 10 ^ 17 : ℝ) := by
    constructor
    · by_contra hlt
      push Not at hlt
      have h4 : (cSch Λ_probe) ^ 4 < (34226922000980791 / 10 ^ 17 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ hlt hcSch_pos.le (by norm_num)
      rw [hcSch_pow4, div_lt_iff₀ (pow_pos h2pi_pos 3)] at h4
      have h2pi3_le : (2 * Real.pi) ^ 3 ≤ (2 * (3.14159265358979323847 : ℝ)) ^ 3 := by
        exact pow_le_pow_left₀ h2pi_pos.le (by linarith) 3
      have hΛ2_ge : (184503875455250748 / 10 ^ 17 : ℝ) ^ 2 ≤ Λ_probe ^ 2 := by nlinarith
      have hnum : (34226922000980791 / 10 ^ 17 : ℝ) ^ 4 *
          (2 * (3.14159265358979323847 : ℝ)) ^ 3 <
          (184503875455250748 / 10 ^ 17 : ℝ) ^ 2 := by norm_num
      nlinarith
    · by_contra hlt
      push Not at hlt
      have h4 : (34226922000980793 / 10 ^ 17 : ℝ) ^ 4 < (cSch Λ_probe) ^ 4 :=
        pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
      rw [hcSch_pow4, lt_div_iff₀ (pow_pos h2pi_pos 3)] at h4
      have h2pi3_ge : (2 * (3.14159265358979323846 : ℝ)) ^ 3 ≤ (2 * Real.pi) ^ 3 := by
        exact pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have hΛ2_le : Λ_probe ^ 2 ≤ (184503875455250760 / 10 ^ 17 : ℝ) ^ 2 := by nlinarith
      have hnum : (184503875455250760 / 10 ^ 17 : ℝ) ^ 2 <
          (34226922000980793 / 10 ^ 17 : ℝ) ^ 4 *
          (2 * (3.14159265358979323846 : ℝ)) ^ 3 := by norm_num
      nlinarith
  have hsq_eq : (cSch Λ_probe * Cs ^ (1 / 4 : ℝ) * lamdB ^ (3 / 4 : ℝ)) ^ 2 =
      Real.sqrt (Cs / k0 ^ 3) * Λ_probe := by
    unfold cSch
    rw [hk0]
    have hlhs : (Real.sqrt Λ_probe / (2 * Real.pi) ^ (3 / 4 : ℝ) *
        Cs ^ (1 / 4 : ℝ) * lamdB ^ (3 / 4 : ℝ)) ^ 2 =
        Λ_probe * (Cs ^ (1 / 2 : ℝ) * lamdB ^ (3 / 2 : ℝ) / (2 * Real.pi) ^ (3 / 2 : ℝ)) := by
      have h1 : (Real.sqrt Λ_probe) ^ 2 = Λ_probe := Real.sq_sqrt hΛ_pos.le
      have h2 : (Cs ^ (1 / 4 : ℝ)) ^ 2 = Cs ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast (Cs ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hCs.le]; norm_num
      have h3 : (lamdB ^ (3 / 4 : ℝ)) ^ 2 = lamdB ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast (lamdB ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hlam.le]; norm_num
      have h4 : ((2 * Real.pi) ^ (3 / 4 : ℝ)) ^ 2 = (2 * Real.pi) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast ((2 * Real.pi) ^ (3 / 4 : ℝ)) 2,
            ← Real.rpow_mul h2pi_pos.le]; norm_num
      calc (Real.sqrt Λ_probe / (2 * Real.pi) ^ (3 / 4 : ℝ) *
              Cs ^ (1 / 4 : ℝ) * lamdB ^ (3 / 4 : ℝ)) ^ 2
          = (Real.sqrt Λ_probe) ^ 2 / ((2 * Real.pi) ^ (3 / 4 : ℝ)) ^ 2 *
              (Cs ^ (1 / 4 : ℝ)) ^ 2 * (lamdB ^ (3 / 4 : ℝ)) ^ 2 := by ring
        _ = Λ_probe / (2 * Real.pi) ^ (3 / 2 : ℝ) *
              Cs ^ (1 / 2 : ℝ) * lamdB ^ (3 / 2 : ℝ) := by rw [h1, h2, h3, h4]
        _ = Λ_probe * (Cs ^ (1 / 2 : ℝ) * lamdB ^ (3 / 2 : ℝ) /
              (2 * Real.pi) ^ (3 / 2 : ℝ)) := by ring
    have hrhs : Real.sqrt (Cs / (2 * Real.pi / lamdB) ^ 3) =
        Cs ^ (1 / 2 : ℝ) * lamdB ^ (3 / 2 : ℝ) / (2 * Real.pi) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have hdiv : Cs / (2 * Real.pi / lamdB) ^ 3 =
          Cs * lamdB ^ 3 / (2 * Real.pi) ^ 3 := by
        rw [div_pow, div_div_eq_mul_div]
      rw [hdiv, Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow hCs.le (by positivity),
          ← Real.rpow_natCast lamdB 3, ← Real.rpow_mul hlam.le,
          ← Real.rpow_natCast (2 * Real.pi) 3, ← Real.rpow_mul h2pi_pos.le]
      norm_num
    rw [hlhs, hrhs]; ring
  have hfloor_nn : 0 ≤ cSch Λ_probe * Cs ^ (1 / 4 : ℝ) * lamdB ^ (3 / 4 : ℝ) := by
    positivity
  refine ⟨hbox, ?_, ?_⟩
  · have hterm_nn : 0 ≤ Cc ^ 2 * σδ ^ 2 * intQ2 := by positivity
    have hsq_le : (cSch Λ_probe * Cs ^ (1 / 4 : ℝ) * lamdB ^ (3 / 4 : ℝ)) ^ 2 ≤ σr ^ 2 := by
      rw [hsq_eq, hσr_sq]
      unfold probeVarFunctional
      linarith
    nlinarith
  · intro hCc hσδ hQ2_pos
    have hterm_pos : 0 < Cc ^ 2 * σδ ^ 2 * intQ2 := by
      exact mul_pos (mul_pos (sq_pos_of_ne_zero hCc) (sq_pos_of_ne_zero hσδ)) hQ2_pos
    have hsq_lt : (cSch Λ_probe * Cs ^ (1 / 4 : ℝ) * lamdB ^ (3 / 4 : ℝ)) ^ 2 < σr ^ 2 := by
      rw [hsq_eq, hσr_sq]
      unfold probeVarFunctional
      linarith
    nlinarith

/-- Theorem 7.1(iii), Eq. `eq:chrom_floor`: Exact chromatic–diffraction floor from the 2D
Heisenberg inequality `gradNormSq · intQ2 ≥ 1` and AM–GM, holding for any pupil (including
arbitrary energy-independent complex static phase plates) satisfying the diamagnetic lower
bound `(1 / k₀²) gradNormSq + C_c² σ_δ² intQ2 ≤ σ_r²`. -/
theorem law5_chromatic_floor
    {σr k0 lamdB Cc σδ gradNormSq intQ2 : ℝ}
    (hlam : 0 < lamdB) (hk0 : k0 = 2 * Real.pi / lamdB)
    (hσδ : 0 ≤ σδ) (hσr_nonneg : 0 ≤ σr)
    (hgrad_nonneg : 0 ≤ gradNormSq) (hintQ2_nonneg : 0 ≤ intQ2)
    (hσr_ge : (1 / k0 ^ 2) * gradNormSq + Cc ^ 2 * σδ ^ 2 * intQ2 ≤ σr ^ 2)
    (hHeisenberg : 1 ≤ gradNormSq * intQ2) :
    Real.sqrt (|Cc| * lamdB * σδ / Real.pi) ≤ σr := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk0_pos : 0 < k0 := by rw [hk0]; positivity
  have ha : 0 ≤ (1 / k0) * Real.sqrt gradNormSq := by positivity
  have hb : 0 ≤ |Cc| * σδ * Real.sqrt intQ2 := by positivity
  have hamgm : 2 * ((1 / k0) * Real.sqrt gradNormSq) * (|Cc| * σδ * Real.sqrt intQ2) ≤
      ((1 / k0) * Real.sqrt gradNormSq) ^ 2 + (|Cc| * σδ * Real.sqrt intQ2) ^ 2 := by
    nlinarith [sq_nonneg ((1 / k0) * Real.sqrt gradNormSq - |Cc| * σδ * Real.sqrt intQ2)]
  have hsq1 : ((1 / k0) * Real.sqrt gradNormSq) ^ 2 = (1 / k0 ^ 2) * gradNormSq := by
    rw [mul_pow, one_div_pow, Real.sq_sqrt hgrad_nonneg]
  have hsq2 : (|Cc| * σδ * Real.sqrt intQ2) ^ 2 = Cc ^ 2 * σδ ^ 2 * intQ2 := by
    rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hintQ2_nonneg]
  have hsqrt_prod : 1 ≤ Real.sqrt gradNormSq * Real.sqrt intQ2 := by
    rw [← Real.sqrt_mul hgrad_nonneg]
    exact Real.one_le_sqrt.mpr hHeisenberg
  have hbound : 2 * |Cc| * σδ / k0 ≤ (1 / k0 ^ 2) * gradNormSq + Cc ^ 2 * σδ ^ 2 * intQ2 := by
    have hmul : 2 * |Cc| * σδ / k0 ≤
        2 * ((1 / k0) * Real.sqrt gradNormSq) * (|Cc| * σδ * Real.sqrt intQ2) := by
      have hfactor : 2 * ((1 / k0) * Real.sqrt gradNormSq) * (|Cc| * σδ * Real.sqrt intQ2) =
          (2 * |Cc| * σδ / k0) * (Real.sqrt gradNormSq * Real.sqrt intQ2) := by ring
      rw [hfactor]
      have hcoef : 0 ≤ 2 * |Cc| * σδ / k0 := by positivity
      nlinarith
    linarith
  have hconv : 2 * |Cc| * σδ / k0 = |Cc| * lamdB * σδ / Real.pi := by
    rw [hk0]
    field_simp [hlam.ne', hpi.ne']
  have hsq_le : |Cc| * lamdB * σδ / Real.pi ≤ σr ^ 2 := by linarith
  have harg_nn : 0 ≤ |Cc| * lamdB * σδ / Real.pi := by positivity
  rw [← Real.sqrt_sq hσr_nonneg]
  exact Real.sqrt_le_sqrt hsq_le

/-- Theorem 7.1(iii), exact attainment by the normalized Gaussian pupil (`C_s = 0`, `Δf₀ = 0`,
`|C_c| σ_δ > 0`): at `gradNormSq = k₀ |C_c| σ_δ` and `intQ2 = 1 / (k₀ |C_c| σ_δ)`,
`probeVarFunctional` equals `|C_c| λ_dB σ_δ / π` identically. -/
theorem law5_chromatic_gaussian_attainment
    {k0 lamdB Cc σδ : ℝ} (hlam : 0 < lamdB) (hk0 : k0 = 2 * Real.pi / lamdB)
    (hCc : Cc ≠ 0) (hσδ : 0 < σδ) :
    probeVarFunctional k0 Cc σδ (k0 * |Cc| * σδ) 0 (1 / (k0 * |Cc| * σδ)) =
      |Cc| * lamdB * σδ / Real.pi := by
  unfold probeVarFunctional
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hCc_pos : 0 < |Cc| := abs_pos.mpr hCc
  rw [hk0]
  have hsq : Cc ^ 2 = |Cc| ^ 2 := (sq_abs Cc).symm
  rw [hsq]
  field_simp [hlam.ne', hpi.ne', hCc_pos.ne', hσδ.ne']
  ring

/-- Theorem 7.1(iv), Eq. `eq:lmag_floors`: Combination with Law 1 — exact cancellation of
relativistic momentum `p₀` and universal voltage-independent magnetic-length resolution floors:
`σ_r ≥ 2 ℓ_mag(B_sat) √(Φ_c^{eff} σ_δ)` (unconditional on spherical aberration, holding even
with arbitrary complex static phase plates; in particular `σ_r ≥ √π ℓ_mag(B_sat) √σ_δ` for
`Φ_c^{eff} = π / 4`), and under the spherical floor `σ_r ≥ c_Sch (4 π Φ_s^{eff})^{1/4} √(ℓ_mag(B_sat) λ_dB)`. -/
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
        Real.sqrt (magneticLength hbar e Bsat * lamdB) ≤ σr) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlam_pos : 0 < lamdB := by rw [hlam]; positivity
  have hlmag_sq : (magneticLength hbar e Bsat) ^ 2 = hbar / (e * Bsat) := by
    unfold magneticLength
    exact Real.sq_sqrt (by positivity)
  have hlmag_pos : 0 < magneticLength hbar e Bsat := by
    unfold magneticLength
    exact Real.sqrt_pos.mpr (by positivity)
  have hκ_pos : 0 < larmorWavenumber e Bsat p0 := by
    unfold larmorWavenumber; positivity
  have hcancel_c : Φc / larmorWavenumber e Bsat p0 * lamdB =
      4 * Real.pi * (magneticLength hbar e Bsat) ^ 2 * Φc := by
    rw [hlmag_sq, hlam]
    unfold larmorWavenumber
    field_simp [he.ne', hBsat.ne', hp0.ne']
    ring
  have hCc_prod : 4 * Real.pi * (magneticLength hbar e Bsat) ^ 2 * Φc ≤ Cc * lamdB := by
    rw [← hcancel_c]
    exact mul_le_mul_of_nonneg_right hCc_law1 hlam_pos.le
  have hCc_nn : 0 ≤ Cc := le_trans (div_nonneg hΦc hκ_pos.le) hCc_law1
  have hchrom2 : 2 * magneticLength hbar e Bsat * Real.sqrt (Φc * σδ) ≤ σr := by
    have hrew : 2 * magneticLength hbar e Bsat * Real.sqrt (Φc * σδ) =
        Real.sqrt (4 * (magneticLength hbar e Bsat) ^ 2 * Φc * σδ) := by
      have h2l : 0 ≤ 2 * magneticLength hbar e Bsat := by positivity
      rw [← Real.sqrt_sq h2l, ← Real.sqrt_mul (sq_nonneg _)]
      congr 1; ring
    rw [hrew]
    refine le_trans (Real.sqrt_le_sqrt ?_) hchrom
    rw [abs_of_nonneg hCc_nn, le_div_iff₀ hpi]
    nlinarith
  have hchrom3 : Real.pi / 4 ≤ Φc →
      Real.sqrt Real.pi * magneticLength hbar e Bsat * Real.sqrt σδ ≤ σr := by
    intro hpi4
    refine le_trans ?_ hchrom2
    have hlhs : Real.sqrt Real.pi * magneticLength hbar e Bsat * Real.sqrt σδ =
        2 * magneticLength hbar e Bsat * Real.sqrt ((Real.pi / 4) * σδ) := by
      have h4 : Real.sqrt (Real.pi / 4 * σδ) = Real.sqrt Real.pi / 2 * Real.sqrt σδ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div hpi.le,
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      rw [h4]; ring
    rw [hlhs]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hpi4 hσδ)) (by positivity)
  have hsph2 : ∀ {Cs Φs Λ_probe : ℝ}, 0 < Φs → 0 < Λ_probe →
      Φs / larmorWavenumber e Bsat p0 ≤ Cs →
      cSch Λ_probe * Cs ^ (1 / 4 : ℝ) * lamdB ^ (3 / 4 : ℝ) ≤ σr →
      cSch Λ_probe * (4 * Real.pi * Φs) ^ (1 / 4 : ℝ) *
        Real.sqrt (magneticLength hbar e Bsat * lamdB) ≤ σr := by
    intro Cs Φs Λ_probe hΦs _hΛ hCs_law1 hsph
    have hcancel_s : Φs / larmorWavenumber e Bsat p0 * lamdB =
        4 * Real.pi * (magneticLength hbar e Bsat) ^ 2 * Φs := by
      rw [hlmag_sq, hlam]
      unfold larmorWavenumber
      field_simp [he.ne', hBsat.ne', hp0.ne']
      ring
    have hCs_prod : 4 * Real.pi * (magneticLength hbar e Bsat) ^ 2 * Φs ≤ Cs * lamdB := by
      rw [← hcancel_s]
      exact mul_le_mul_of_nonneg_right hCs_law1 hlam_pos.le
    have hCs_pos : 0 < Cs := lt_of_lt_of_le (div_pos hΦs hκ_pos) hCs_law1
    have hpow_le : (4 * Real.pi * (magneticLength hbar e Bsat) ^ 2 * Φs) ^ (1 / 4 : ℝ) ≤
        (Cs * lamdB) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hCs_prod (by norm_num)
    have hsplit_lhs : (4 * Real.pi * (magneticLength hbar e Bsat) ^ 2 * Φs) ^ (1 / 4 : ℝ) *
        Real.sqrt lamdB =
        (4 * Real.pi * Φs) ^ (1 / 4 : ℝ) * Real.sqrt (magneticLength hbar e Bsat * lamdB) := by
      have hre : 4 * Real.pi * (magneticLength hbar e Bsat) ^ 2 * Φs =
          (4 * Real.pi * Φs) * (magneticLength hbar e Bsat) ^ 2 := by ring
      rw [hre, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (magneticLength hbar e Bsat) 2,
          ← Real.rpow_mul hlmag_pos.le]
      norm_num
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul hlmag_pos.le]
      ring
    have hsplit_rhs : (Cs * lamdB) ^ (1 / 4 : ℝ) * Real.sqrt lamdB =
        Cs ^ (1 / 4 : ℝ) * lamdB ^ (3 / 4 : ℝ) := by
      rw [Real.mul_rpow hCs_pos.le hlam_pos.le, Real.sqrt_eq_rpow, mul_assoc,
          ← Real.rpow_add hlam_pos]
      norm_num
    have hcSch_nn : 0 ≤ cSch Λ_probe := by
      unfold cSch; exact div_nonneg (Real.sqrt_nonneg _) (by positivity)
    refine le_trans ?_ hsph
    calc cSch Λ_probe * (4 * Real.pi * Φs) ^ (1 / 4 : ℝ) *
            Real.sqrt (magneticLength hbar e Bsat * lamdB)
        = cSch Λ_probe * ((4 * Real.pi * Φs) ^ (1 / 4 : ℝ) *
            Real.sqrt (magneticLength hbar e Bsat * lamdB)) := by ring
      _ = cSch Λ_probe * ((4 * Real.pi * (magneticLength hbar e Bsat) ^ 2 * Φs) ^ (1 / 4 : ℝ) *
            Real.sqrt lamdB) := by rw [← hsplit_lhs]
      _ ≤ cSch Λ_probe * ((Cs * lamdB) ^ (1 / 4 : ℝ) * Real.sqrt lamdB) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow_le (Real.sqrt_nonneg _)) hcSch_nn
      _ = cSch Λ_probe * (Cs ^ (1 / 4 : ℝ) * lamdB ^ (3 / 4 : ℝ)) := by rw [hsplit_rhs]
      _ = cSch Λ_probe * Cs ^ (1 / 4 : ℝ) * lamdB ^ (3 / 4 : ℝ) := by ring
  exact ⟨hCc_prod, hchrom2, hchrom3, hsph2⟩

end ChargedParticleOptics
