-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ChargedParticleOptics.Defs
public import ChargedParticleOptics.Law1

/-!
# Law 2: 3D Static Magnetic Multipole Chromatic Matrix Law

Formalizes all three parts of Theorem 4.1 (`thm:law2`):
- Part (i): Symplectic Wronskian conservation `M⁻¹ = (X'_lab(z_i))ᵀ`, exact symmetric
  positive-definite Dirichlet matrix identity `C_c = (1/2) ∫ (X'_lab)ᵀ X'_lab dz ≻ 0`
  (Eq. `eq:Cc_mat_id`)
- Part (ii): Shielded and unshielded low-field working-distance Loewner floors
- Part (iii): Larmor-frame radial differential inequality `u'' ≥ -Λ_max u`, universal
  3D bore-saturation Loewner floor `C_c ⪰ (π / (8 √Λ_max)) (I₂ + M⁻¹ M⁻ᵀ)`
  (Eq. `eq:Cc_loewner`), strictness for 2D stigmatic columns, and exact pure round-lens
  recovery of Theorem 3.1's `(π / (4 κ_max)) (1 + |M|⁻²) I₂`
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Matrix

namespace ChargedParticleOptics

/-! ### Private Matrix & Radial Sturm Helpers -/

private lemma dotProduct_matIntegral_mulVec
    {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hF_cont : ∀ i j, ContinuousOn (fun z => F z i j) (Icc a b))
    (v : Fin 2 → ℝ) :
    dotProduct v (matIntegral F a b *ᵥ v) = ∫ z in a..b, dotProduct v (F z *ᵥ v) := by
  have hint : ∀ i j : Fin 2, IntervalIntegrable (fun z => F z i j) volume a b :=
    fun i j => (hF_cont i j).intervalIntegrable_of_Icc hab
  have h1 : dotProduct v (matIntegral F a b *ᵥ v) =
      v 0 * (v 0 * ∫ z in a..b, F z 0 0) + v 0 * (v 1 * ∫ z in a..b, F z 0 1) +
      v 1 * (v 0 * ∫ z in a..b, F z 1 0) + v 1 * (v 1 * ∫ z in a..b, F z 1 1) := by
    simp only [dotProduct, Matrix.mulVec, matIntegral, Matrix.of_apply, Fin.sum_univ_two]
    ring
  have h2 : (fun z => dotProduct v (F z *ᵥ v)) = fun z =>
      (v 0 * v 0) * F z 0 0 + (v 0 * v 1) * F z 0 1 +
      (v 1 * v 0) * F z 1 0 + (v 1 * v 1) * F z 1 1 := by
    funext z
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  rw [h1, h2]
  have i00 := (hint 0 0).const_mul (v 0 * v 0)
  have i01 := (hint 0 1).const_mul (v 0 * v 1)
  have i10 := (hint 1 0).const_mul (v 1 * v 0)
  have i11 := (hint 1 1).const_mul (v 1 * v 1)
  rw [intervalIntegral.integral_add ((i00.add i01).add i10) i11,
      intervalIntegral.integral_add (i00.add i01) i10,
      intervalIntegral.integral_add i00 i01,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

private lemma dotProduct_CcMag_mulVec
    {z_o z_i : ℝ} (hzi : z_o ≤ z_i)
    {X' : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hX'_cont : ∀ i j, ContinuousOn (fun z => X' z i j) (Icc z_o z_i))
    (v : Fin 2 → ℝ) :
    dotProduct v (CcMagMatrix X' z_o z_i *ᵥ v) =
      (1 / 2 : ℝ) * ∫ z in z_o..z_i, ((X' z *ᵥ v) 0 ^ 2 + (X' z *ᵥ v) 1 ^ 2) := by
  unfold CcMagMatrix
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  have hF_cont : ∀ i j, ContinuousOn (fun z => ((X' z)ᵀ * X' z) i j) (Icc z_o z_i) := by
    intro i j
    have heq : (fun z => ((X' z)ᵀ * X' z) i j) =
        fun z => X' z 0 i * X' z 0 j + X' z 1 i * X' z 1 j := by
      funext z; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    rw [heq]
    exact ((hX'_cont 0 i).mul (hX'_cont 0 j)).add ((hX'_cont 1 i).mul (hX'_cont 1 j))
  rw [dotProduct_matIntegral_mulVec hzi hF_cont v]
  congr 1
  funext z
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  ring

private lemma hasDerivAt_sqrt_pos {φ : ℝ → ℝ} {φ' t : ℝ} (hφ : HasDerivAt φ φ' t) (hφp : 0 < φ t) :
    HasDerivAt (fun x => Real.sqrt (φ x)) (φ' / (2 * Real.sqrt (φ t))) t := by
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

private lemma lab_vector_radial_inequality
    {p0 q Λ z : ℝ} (hp0 : 0 < p0)
    {B B' g1 g2 : ℝ → ℝ} {x0 x1 x0' x1' x0'' x1'' : ℝ → ℝ}
    (hode0 : p0 * x0'' z + q * B z * (-x1' z) + (1 / 2 : ℝ) * q * B' z * (-x1 z) +
      q * (g1 z * x0 z - g2 z * x1 z) = 0)
    (hode1 : p0 * x1'' z + q * B z * x0' z + (1 / 2 : ℝ) * q * B' z * x0 z +
      q * (-g2 z * x0 z - g1 z * x1 z) = 0)
    (hbound : (q * B z / (2 * p0)) ^ 2 + |q| / p0 * quadrupoleStrength (g1 z) (g2 z) ≤ Λ)
    (hx_pos : 0 < x0 z ^ 2 + x1 z ^ 2)
    (hx0 : HasDerivAt x0 (x0' z) z) (hx1 : HasDerivAt x1 (x1' z) z)
    (hx0' : HasDerivAt x0' (x0'' z) z) (hx1' : HasDerivAt x1' (x1'' z) z) :
    let u := fun t => Real.sqrt (x0 t ^ 2 + x1 t ^ 2)
    let u' := fun t => (x0 t * x0' t + x1 t * x1' t) / Real.sqrt (x0 t ^ 2 + x1 t ^ 2)
    let u''_val := ((x0' z ^ 2 + x1' z ^ 2 + x0 z * x0'' z + x1 z * x1'' z) * (x0 z ^ 2 + x1 z ^ 2) -
      (x0 z * x0' z + x1 z * x1' z) ^ 2) / ((x0 z ^ 2 + x1 z ^ 2) * Real.sqrt (x0 z ^ 2 + x1 z ^ 2))
    HasDerivAt u (u' z) z ∧
    HasDerivAt u' u''_val z ∧
    -Λ * u z ≤ u''_val ∧
    (u' z) ^ 2 ≤ x0' z ^ 2 + x1' z ^ 2 := by
  dsimp only
  set S := x0 z ^ 2 + x1 z ^ 2
  have hS : 0 < S := hx_pos
  have hsqS : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS
  have hdS : HasDerivAt (fun t => x0 t ^ 2 + x1 t ^ 2) (2 * (x0 z * x0' z + x1 z * x1' z)) z := by
    have h1 := (hx0.pow 2).add (hx1.pow 2)
    have hval : (2 : ℕ) * x0 z ^ (2 - 1) * x0' z + (2 : ℕ) * x1 z ^ (2 - 1) * x1' z =
        2 * (x0 z * x0' z + x1 z * x1' z) := by push_cast; ring
    rwa [hval] at h1
  have hdu : HasDerivAt (fun t => Real.sqrt (x0 t ^ 2 + x1 t ^ 2))
      ((x0 z * x0' z + x1 z * x1' z) / Real.sqrt S) z := by
    have h1 := hasDerivAt_sqrt_pos hdS hS
    have hval : 2 * (x0 z * x0' z + x1 z * x1' z) / (2 * Real.sqrt S) =
        (x0 z * x0' z + x1 z * x1' z) / Real.sqrt S := by field_simp [hsqS.ne']
    rwa [hval] at h1
  have hdnum : HasDerivAt (fun t => x0 t * x0' t + x1 t * x1' t)
      (x0' z ^ 2 + x1' z ^ 2 + x0 z * x0'' z + x1 z * x1'' z) z := by
    have h1 := (hx0.mul hx0').add (hx1.mul hx1')
    have hval : (x0' z * x0' z + x0 z * x0'' z) + (x1' z * x1' z + x1 z * x1'' z) =
        x0' z ^ 2 + x1' z ^ 2 + x0 z * x0'' z + x1 z * x1'' z := by ring
    rwa [hval] at h1
  have hdu' : HasDerivAt
      (fun t => (x0 t * x0' t + x1 t * x1' t) / Real.sqrt (x0 t ^ 2 + x1 t ^ 2))
      (((x0' z ^ 2 + x1' z ^ 2 + x0 z * x0'' z + x1 z * x1'' z) * S -
        (x0 z * x0' z + x1 z * x1' z) ^ 2) / (S * Real.sqrt S)) z := by
    have h1 := hdnum.div hdu hsqS.ne'
    have hval : ((x0' z ^ 2 + x1' z ^ 2 + x0 z * x0'' z + x1 z * x1'' z) * Real.sqrt S -
        (x0 z * x0' z + x1 z * x1' z) * ((x0 z * x0' z + x1 z * x1' z) / Real.sqrt S)) /
        (Real.sqrt S) ^ 2 =
        ((x0' z ^ 2 + x1' z ^ 2 + x0 z * x0'' z + x1 z * x1'' z) * S -
          (x0 z * x0' z + x1 z * x1' z) ^ 2) / (S * Real.sqrt S) := by
      have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS.le
      field_simp [hS.ne', hsqS.ne']
      rw [hsq]; ring
    rwa [hval] at h1
  refine ⟨hdu, hdu', ?_, ?_⟩
  · -- Prove -Λ * √S ≤ u''_val by completing the centrifugal square in the lab frame
    have hdot_x'' : x0 z * x0'' z + x1 z * x1'' z =
        -(q * B z / p0) * (x1 z * x0' z - x0 z * x1' z) -
        (q / p0) * (g1 z * (x0 z ^ 2 - x1 z ^ 2) - 2 * g2 z * x0 z * x1 z) := by
      have hcomb : p0 * (x0 z * x0'' z + x1 z * x1'' z) =
          -(q * B z) * (x1 z * x0' z - x0 z * x1' z) -
          q * (g1 z * (x0 z ^ 2 - x1 z ^ 2) - 2 * g2 z * x0 z * x1 z) := by
        linear_combination x0 z * hode0 + x1 z * hode1
      field_simp [hp0.ne']
      linarith
    -- Bound the quadrupole quadratic form via Cauchy-Schwarz
    have hquad_le : |g1 z * (x0 z ^ 2 - x1 z ^ 2) - 2 * g2 z * x0 z * x1 z| ≤
        quadrupoleStrength (g1 z) (g2 z) * S := by
      unfold quadrupoleStrength
      have hsq_id : (g1 z * (x0 z ^ 2 - x1 z ^ 2) - 2 * g2 z * x0 z * x1 z) ^ 2 +
          (g2 z * (x0 z ^ 2 - x1 z ^ 2) + 2 * g1 z * x0 z * x1 z) ^ 2 =
          (g1 z ^ 2 + g2 z ^ 2) * S ^ 2 := by
        simp only [S]; ring
      have hsq_le : (g1 z * (x0 z ^ 2 - x1 z ^ 2) - 2 * g2 z * x0 z * x1 z) ^ 2 ≤
          (Real.sqrt (g1 z ^ 2 + g2 z ^ 2) * S) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith [sq_nonneg (g2 z * (x0 z ^ 2 - x1 z ^ 2) + 2 * g1 z * x0 z * x1 z)]
      have hrhs_nn : 0 ≤ Real.sqrt (g1 z ^ 2 + g2 z ^ 2) * S := by positivity
      exact abs_le_of_sq_le_sq hsq_le hrhs_nn
    have hq_quad : -(q / p0) * (g1 z * (x0 z ^ 2 - x1 z ^ 2) - 2 * g2 z * x0 z * x1 z) ≥
        -(|q| / p0 * quadrupoleStrength (g1 z) (g2 z) * S) := by
      have habs : |(q / p0) * (g1 z * (x0 z ^ 2 - x1 z ^ 2) - 2 * g2 z * x0 z * x1 z)| ≤
          |q| / p0 * quadrupoleStrength (g1 z) (g2 z) * S := by
        rw [abs_mul, abs_div, abs_of_pos hp0]
        have hm := mul_le_mul_of_nonneg_left hquad_le (by positivity : 0 ≤ |q| / p0)
        linarith [show |q| / p0 * (quadrupoleStrength (g1 z) (g2 z) * S) =
          |q| / p0 * quadrupoleStrength (g1 z) (g2 z) * S by ring]
      linarith [(abs_le.mp habs).2]
    set κ := q * B z / (2 * p0)
    set L := x1 z * x0' z - x0 z * x1' z
    have hlag : (x0' z ^ 2 + x1' z ^ 2) * S - (x0 z * x0' z + x1 z * x1' z) ^ 2 = L ^ 2 := by
      simp only [S, L]; ring
    have hnum_ge : -Λ * S ^ 2 ≤
        (x0' z ^ 2 + x1' z ^ 2 + x0 z * x0'' z + x1 z * x1'' z) * S -
          (x0 z * x0' z + x1 z * x1' z) ^ 2 := by
      have hrew : (x0' z ^ 2 + x1' z ^ 2 + x0 z * x0'' z + x1 z * x1'' z) * S -
          (x0 z * x0' z + x1 z * x1' z) ^ 2 =
          (L - κ * S) ^ 2 - κ ^ 2 * S ^ 2 -
          (q / p0) * (g1 z * (x0 z ^ 2 - x1 z ^ 2) - 2 * g2 z * x0 z * x1 z) * S := by
        have h2k : q * B z / p0 = 2 * κ := by simp only [κ]; ring
        have hadd : x0' z ^ 2 + x1' z ^ 2 + x0 z * x0'' z + x1 z * x1'' z =
            (x0' z ^ 2 + x1' z ^ 2) + (x0 z * x0'' z + x1 z * x1'' z) := by ring
        rw [hadd, hdot_x'', h2k]
        linear_combination hlag
      rw [hrew]
      have hsq_nn : 0 ≤ (L - κ * S) ^ 2 := sq_nonneg _
      have hq_mul := mul_le_mul_of_nonneg_right hq_quad hS.le
      have hΛ_mul := mul_le_mul_of_nonneg_right hbound (sq_nonneg S)
      nlinarith
    rw [le_div_iff₀ (mul_pos hS hsqS)]
    have hlhs : (-Λ * Real.sqrt S) * (S * Real.sqrt S) = -Λ * S ^ 2 := by
      have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS.le
      calc (-Λ * Real.sqrt S) * (S * Real.sqrt S) = -Λ * (S * Real.sqrt S ^ 2) := by ring
        _ = -Λ * S ^ 2 := by rw [hsq]; ring
    nlinarith [hlhs, hnum_ge]
  · -- (u')^2 ≤ (x0')^2 + (x1')^2
    rw [div_pow, Real.sq_sqrt hS.le, div_le_iff₀ hS]
    nlinarith [sq_nonneg (x1 z * x0' z - x0 z * x1' z)]

/-- Core radial Sturm comparison for a 2D lab-frame ray starting at `x(a) = 0`, `x'(a) ≠ 0`
with `κ² + (|q|/p₀) ‖G‖ ≤ Λ` on `[a, b]` and `√Λ (b - a) < π`.
Proves `u(z) ≥ (w / √Λ) sin(√Λ (z - a)) > 0` on `(a, b]`; when additionally `√Λ (b - a) ≤ π / 2`,
proves `w² ∫_a^b cos²(√Λ (z - a)) dz ≤ ∫_a^b ‖x'(z)‖² dz`. -/
private lemma lab_ray_radial_sturm
    {a b p0 q Λ : ℝ} (hab : a < b) (hp0 : 0 < p0) (hΛ : 0 < Λ)
    (hba_lt_pi : Real.sqrt Λ * (b - a) < Real.pi)
    {B B' g1 g2 x0 x1 x0' x1' x0'' x1'' : ℝ → ℝ}
    (hx0 : ∀ z ∈ Icc a b, HasDerivAt x0 (x0' z) z)
    (hx1 : ∀ z ∈ Icc a b, HasDerivAt x1 (x1' z) z)
    (hx0' : ∀ z ∈ Icc a b, HasDerivAt x0' (x0'' z) z)
    (hx1' : ∀ z ∈ Icc a b, HasDerivAt x1' (x1'' z) z)
    (hx0'_cont : ContinuousOn x0' (Icc a b))
    (hx1'_cont : ContinuousOn x1' (Icc a b))
    (hode0 : ∀ z ∈ Icc a b,
      p0 * x0'' z + q * B z * (-x1' z) + (1 / 2 : ℝ) * q * B' z * (-x1 z) +
      q * (g1 z * x0 z - g2 z * x1 z) = 0)
    (hode1 : ∀ z ∈ Icc a b,
      p0 * x1'' z + q * B z * x0' z + (1 / 2 : ℝ) * q * B' z * x0 z +
      q * (-g2 z * x0 z - g1 z * x1 z) = 0)
    (hbound : ∀ z ∈ Icc a b,
      (q * B z / (2 * p0)) ^ 2 + |q| / p0 * quadrupoleStrength (g1 z) (g2 z) ≤ Λ)
    (hx0a : x0 a = 0) (hx1a : x1 a = 0)
    (hw_pos : 0 < x0' a ^ 2 + x1' a ^ 2) :
    let s := Real.sqrt Λ
    let w := Real.sqrt (x0' a ^ 2 + x1' a ^ 2)
    (∀ z ∈ Ioc a b, w / s * Real.sin (s * (z - a)) ≤ Real.sqrt (x0 z ^ 2 + x1 z ^ 2) ∧
      0 < x0 z ^ 2 + x1 z ^ 2) ∧
    (s * (b - a) ≤ Real.pi / 2 →
      w ^ 2 * ∫ z in a..b, (Real.cos (s * (z - a))) ^ 2 ≤
        ∫ z in a..b, (x0' z ^ 2 + x1' z ^ 2)) := by
  dsimp only
  set s := Real.sqrt Λ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hΛ
  have hs_sq : s ^ 2 = Λ := Real.sq_sqrt hΛ.le
  set w := Real.sqrt (x0' a ^ 2 + x1' a ^ 2)
  have hw : 0 < w := Real.sqrt_pos.mpr hw_pos
  have hw_sq : w ^ 2 = x0' a ^ 2 + x1' a ^ 2 := Real.sq_sqrt hw_pos.le
  set u := fun t => Real.sqrt (x0 t ^ 2 + x1 t ^ 2)
  set u' := fun t => (x0 t * x0' t + x1 t * x1' t) / Real.sqrt (x0 t ^ 2 + x1 t ^ 2)
  set hbar := fun t => (w / s) * Real.sin (s * (t - a))
  set hbar' := fun t => w * Real.cos (s * (t - a))
  set hbar'' := fun t => -(Λ * hbar t)
  set W := fun t => u' t * hbar t - u t * hbar' t
  have hhb_d : ∀ z : ℝ, HasDerivAt hbar (hbar' z) z := fun z => by
    have hlin : HasDerivAt (fun t => s * (t - a)) s z := by
      simpa using ((hasDerivAt_id z).sub_const a).const_mul s
    have h1 := ((Real.hasDerivAt_sin (s * (z - a))).comp z hlin).const_mul (w / s)
    have hval : w / s * (Real.cos (s * (z - a)) * s) = hbar' z := by
      simp only [hbar']; field_simp [hs_pos.ne']
    rwa [hval] at h1
  have hhb'_d : ∀ z : ℝ, HasDerivAt hbar' (hbar'' z) z := fun z => by
    have hlin : HasDerivAt (fun t => s * (t - a)) s z := by
      simpa using ((hasDerivAt_id z).sub_const a).const_mul s
    have h1 := ((Real.hasDerivAt_cos (s * (z - a))).comp z hlin).const_mul w
    have hval : w * (-Real.sin (s * (z - a)) * s) = hbar'' z := by
      simp only [hbar'', hbar]; field_simp [hs_pos.ne']; rw [← hs_sq]; ring
    rwa [hval] at h1
  have hhb_pos : ∀ z ∈ Ioc a b, 0 < hbar z := fun z hz => by
    simp only [hbar]
    refine mul_pos (div_pos hw hs_pos) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
    · exact mul_pos hs_pos (sub_pos.mpr hz.1)
    · have : s * (z - a) ≤ s * (b - a) := mul_le_mul_of_nonneg_left (by linarith [hz.2]) hs_pos.le
      have hlt_pi : s * (b - a) < Real.pi := hba_lt_pi
      linarith
  -- Right-limit properties at a+
  have hx0_slope : Tendsto (fun t => x0 (a + t) / t) (𝓝[>] 0) (𝓝 (x0' a)) := by
    simpa [slope, hx0a, div_eq_inv_mul] using
      (hx0 a (left_mem_Icc.mpr hab.le)).tendsto_slope_zero_right
  have hx1_slope : Tendsto (fun t => x1 (a + t) / t) (𝓝[>] 0) (𝓝 (x1' a)) := by
    simpa [slope, hx1a, div_eq_inv_mul] using
      (hx1 a (left_mem_Icc.mpr hab.le)).tendsto_slope_zero_right
  have hu_slope : Tendsto (fun t => u (a + t) / t) (𝓝[>] 0) (𝓝 w) := by
    have hsq_lim : Tendsto (fun t => Real.sqrt ((x0 (a + t) / t) ^ 2 + (x1 (a + t) / t) ^ 2))
        (𝓝[>] 0) (𝓝 w) :=
      ((hx0_slope.pow 2).add (hx1_slope.pow 2)).sqrt
    refine hsq_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [u]
    rw [div_pow, div_pow, ← add_div, Real.sqrt_div (by positivity), Real.sqrt_sq ht.le]
  have hu_pos_near : ∃ δ > 0, ∀ z ∈ Ioo a (a + δ), 0 < x0 z ^ 2 + x1 z ^ 2 := by
    have hev := (tendsto_order.mp hu_slope).1 (w / 2) (half_lt_self hw)
    rw [eventually_nhdsWithin_iff] at hev
    rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ_pos, hδ⟩
    refine ⟨δ, hδ_pos, fun z hz => ?_⟩
    have hd : dist (z - a) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hz.1)]; linarith [hz.2]
    have hgt := hδ hd (sub_pos.mpr hz.1)
    rw [add_sub_cancel] at hgt
    have hup : 0 < u z := by
      have : 0 < u z / (z - a) := lt_trans (half_pos hw) hgt
      exact (div_pos_iff_of_pos_right (sub_pos.mpr hz.1)).mp this
    by_contra hle
    push Not at hle
    have h0 : x0 z ^ 2 + x1 z ^ 2 = 0 := le_antisymm hle (by positivity)
    simp [u, h0] at hup
  have hW_lim : Tendsto (fun t => W (a + t)) (𝓝[>] 0) (𝓝 0) := by
    have hx0'_lim : Tendsto (fun t => x0' (a + t)) (𝓝[>] 0) (𝓝 (x0' a)) := by
      have h1 : Tendsto (fun t : ℝ => a + t) (𝓝[>] 0) (𝓝[Icc a b] a) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have := (by fun_prop : Continuous fun t : ℝ => a + t).continuousAt (x := (0 : ℝ))
          simpa using this.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab)] with t ht
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact (hx0'_cont a (left_mem_Icc.mpr hab.le)).tendsto.comp h1
    have hx1'_lim : Tendsto (fun t => x1' (a + t)) (𝓝[>] 0) (𝓝 (x1' a)) := by
      have h1 : Tendsto (fun t : ℝ => a + t) (𝓝[>] 0) (𝓝[Icc a b] a) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have := (by fun_prop : Continuous fun t : ℝ => a + t).continuousAt (x := (0 : ℝ))
          simpa using this.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab)] with t ht
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact (hx1'_cont a (left_mem_Icc.mpr hab.le)).tendsto.comp h1
    have hu'_lim : Tendsto (fun t => u' (a + t)) (𝓝[>] 0) (𝓝 w) := by
      have hnum := (hx0_slope.mul hx0'_lim).add (hx1_slope.mul hx1'_lim)
      have hdiv := hnum.div hu_slope hw.ne'
      have hval : (x0' a * x0' a + x1' a * x1' a) / w = w := by
        rw [div_eq_iff hw.ne']; nlinarith [hw_sq]
      rw [hval] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [Pi.div_apply, u', u]
      field_simp [ht.ne']
    have hu_lim : Tendsto (fun t => u (a + t)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ => u (a + t) / t * t) (𝓝[>] 0) (𝓝 (w * 0)) :=
        hu_slope.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
      rw [mul_zero] at h0
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      field_simp [ht.ne']
    have hhb_lim : Tendsto (fun t => hbar (a + t)) (𝓝[>] 0) (𝓝 0) := by
      have := (by fun_prop : Continuous fun t : ℝ => hbar (a + t)).continuousAt (x := (0 : ℝ))
      simpa [hbar] using this.tendsto.mono_left nhdsWithin_le_nhds
    have hhb'_lim : Tendsto (fun t => hbar' (a + t)) (𝓝[>] 0) (𝓝 w) := by
      have := (by fun_prop : Continuous fun t : ℝ => hbar' (a + t)).continuousAt (x := (0 : ℝ))
      simpa [hbar'] using this.tendsto.mono_left nhdsWithin_le_nhds
    have hsub := (hu'_lim.mul hhb_lim).sub (hu_lim.mul hhb'_lim)
    simpa [W] using hsub
  have hratio_lim : Tendsto (fun t => u (a + t) / hbar (a + t)) (𝓝[>] 0) (𝓝 1) := by
    have hhb_slope : Tendsto (fun t => hbar (a + t) / t) (𝓝[>] 0) (𝓝 w) := by
      have hts := (hhb_d a).tendsto_slope_zero_right
      simpa [slope, hbar, hbar', div_eq_inv_mul] using hts
    have hdiv := hu_slope.div hhb_slope hw.ne'
    rw [div_self hw.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [Pi.div_apply]
    field_simp [ht.ne']
  -- Helper: on any (a, c] ⊆ (a, b] where x0^2 + x1^2 > 0 on (a, c), W ≥ 0 and u ≥ hbar on (a, c)
  have hW_and_ratio : ∀ c ∈ Ioc a b, (∀ z ∈ Ioo a c, 0 < x0 z ^ 2 + x1 z ^ 2) →
      (∀ z ∈ Ioo a c, 0 ≤ W z) ∧ (∀ z ∈ Ioo a c, hbar z ≤ u z) := by
    intro c hc hpos_c
    have hW_mono : MonotoneOn W (Ioo a c) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioo a c)
      · intro z hz
        have hzab : z ∈ Icc a b := ⟨hz.1.le, le_trans hz.2.le hc.2⟩
        have hrad := lab_vector_radial_inequality hp0 (hode0 z hzab) (hode1 z hzab)
          (hbound z hzab) (hpos_c z hz) (hx0 z hzab) (hx1 z hzab) (hx0' z hzab) (hx1' z hzab)
        exact (((hrad.2.1.mul (hhb_d z)).sub (hrad.1.mul (hhb'_d z))).continuousAt).continuousWithinAt
      · intro z hz
        rw [interior_Ioo] at hz
        have hzab : z ∈ Icc a b := ⟨hz.1.le, le_trans hz.2.le hc.2⟩
        have hrad := lab_vector_radial_inequality hp0 (hode0 z hzab) (hode1 z hzab)
          (hbound z hzab) (hpos_c z hz) (hx0 z hzab) (hx1 z hzab) (hx0' z hzab) (hx1' z hzab)
        exact (((hrad.2.1.mul (hhb_d z)).sub (hrad.1.mul (hhb'_d z))).differentiableAt).differentiableWithinAt
      · intro z hz
        rw [interior_Ioo] at hz
        have hzab : z ∈ Icc a b := ⟨hz.1.le, le_trans hz.2.le hc.2⟩
        have hrad := lab_vector_radial_inequality hp0 (hode0 z hzab) (hode1 z hzab)
          (hbound z hzab) (hpos_c z hz) (hx0 z hzab) (hx1 z hzab) (hx0' z hzab) (hx1' z hzab)
        have hWd := (hrad.2.1.mul (hhb_d z)).sub (hrad.1.mul (hhb'_d z))
        change 0 ≤ deriv (u' * hbar - u * hbar') z
        rw [hWd.deriv]
        have hhb_p := hhb_pos z ⟨hz.1, le_trans hz.2.le hc.2⟩
        have hsimp : ((((x0' z ^ 2 + x1' z ^ 2 + x0 z * x0'' z + x1 z * x1'' z) * (x0 z ^ 2 + x1 z ^ 2) -
            (x0 z * x0' z + x1 z * x1' z) ^ 2) / ((x0 z ^ 2 + x1 z ^ 2) * Real.sqrt (x0 z ^ 2 + x1 z ^ 2))) *
            hbar z + u' z * hbar' z) - (u' z * hbar' z + u z * hbar'' z) =
            ((((x0' z ^ 2 + x1' z ^ 2 + x0 z * x0'' z + x1 z * x1'' z) * (x0 z ^ 2 + x1 z ^ 2) -
              (x0 z * x0' z + x1 z * x1' z) ^ 2) / ((x0 z ^ 2 + x1 z ^ 2) * Real.sqrt (x0 z ^ 2 + x1 z ^ 2))) +
              Λ * u z) * hbar z := by
          simp only [hbar'']; ring
        rw [hsimp]
        exact mul_nonneg (by linarith [hrad.2.2.1]) hhb_p.le
    have hW_nn : ∀ z ∈ Ioo a c, 0 ≤ W z := by
      intro z hz
      refine le_of_tendsto hW_lim ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hz.1)] with t ht
      exact hW_mono ⟨by linarith [ht.1], by linarith [ht.2, hz.2]⟩ hz (by linarith [ht.2])
    have hq_mono : MonotoneOn (fun z => u z / hbar z) (Ioo a c) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioo a c)
      · intro z hz
        have hzab : z ∈ Icc a b := ⟨hz.1.le, le_trans hz.2.le hc.2⟩
        have hrad := lab_vector_radial_inequality hp0 (hode0 z hzab) (hode1 z hzab)
          (hbound z hzab) (hpos_c z hz) (hx0 z hzab) (hx1 z hzab) (hx0' z hzab) (hx1' z hzab)
        exact ((hrad.1.div (hhb_d z) (hhb_pos z ⟨hz.1, le_trans hz.2.le hc.2⟩).ne').continuousAt).continuousWithinAt
      · intro z hz
        rw [interior_Ioo] at hz
        have hzab : z ∈ Icc a b := ⟨hz.1.le, le_trans hz.2.le hc.2⟩
        have hrad := lab_vector_radial_inequality hp0 (hode0 z hzab) (hode1 z hzab)
          (hbound z hzab) (hpos_c z hz) (hx0 z hzab) (hx1 z hzab) (hx0' z hzab) (hx1' z hzab)
        exact ((hrad.1.div (hhb_d z) (hhb_pos z ⟨hz.1, le_trans hz.2.le hc.2⟩).ne').differentiableAt).differentiableWithinAt
      · intro z hz
        rw [interior_Ioo] at hz
        have hzab : z ∈ Icc a b := ⟨hz.1.le, le_trans hz.2.le hc.2⟩
        have hrad := lab_vector_radial_inequality hp0 (hode0 z hzab) (hode1 z hzab)
          (hbound z hzab) (hpos_c z hz) (hx0 z hzab) (hx1 z hzab) (hx0' z hzab) (hx1' z hzab)
        have hqd := hrad.1.div (hhb_d z) (hhb_pos z ⟨hz.1, le_trans hz.2.le hc.2⟩).ne'
        change 0 ≤ deriv (u / hbar) z
        rw [hqd.deriv]
        exact div_nonneg (hW_nn z hz) (sq_nonneg _)
    have hge : ∀ z ∈ Ioo a c, hbar z ≤ u z := by
      intro z hz
      have h1 : 1 ≤ u z / hbar z := by
        refine le_of_tendsto hratio_lim ?_
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hz.1)] with t ht
        exact hq_mono ⟨by linarith [ht.1], by linarith [ht.2, hz.2]⟩ hz (by linarith [ht.2])
      exact (one_le_div (hhb_pos z ⟨hz.1, le_trans hz.2.le hc.2⟩)).mp h1
    exact ⟨hW_nn, hge⟩
  -- Step 1: Prove x0^2 + x1^2 > 0 on all of (a, b]
  have hpos_all : ∀ z ∈ Ioc a b, 0 < x0 z ^ 2 + x1 z ^ 2 := by
    by_contra hneg
    push Not at hneg
    set S0 := {z ∈ Ioc a b | x0 z ^ 2 + x1 z ^ 2 ≤ 0}
    have hS0_ne : S0.Nonempty := by rcases hneg with ⟨z, hz, hle⟩; exact ⟨z, hz, hle⟩
    have hS0_bdd : BddBelow S0 := ⟨a, fun z hz => hz.1.1.le⟩
    set z1 := sInf S0
    rcases hu_pos_near with ⟨δ, hδ_pos, hδ_pos_x⟩
    have hz1_gt : a < z1 := by
      have hle : min (a + δ) b ≤ z1 := by
        refine le_csInf hS0_ne fun z hz => ?_
        by_contra hlt
        push Not at hlt
        have hgt := hδ_pos_x z ⟨hz.1.1, lt_of_lt_of_le hlt (min_le_left _ _)⟩
        linarith [hz.2]
      exact lt_of_lt_of_le (lt_min (by linarith) hab) hle
    have hz1_le : z1 ≤ b := by
      rcases hS0_ne with ⟨z, hz, _⟩
      exact le_trans (csInf_le hS0_bdd ⟨hz, ‹_›⟩) hz.2
    have hz1_mem : z1 ∈ Icc a b := ⟨hz1_gt.le, hz1_le⟩
    have hpos_lt : ∀ z ∈ Ioo a z1, 0 < x0 z ^ 2 + x1 z ^ 2 := by
      intro z hz
      by_contra hle
      push Not at hle
      have hmem : z ∈ S0 := ⟨⟨hz.1, le_trans hz.2.le hz1_le⟩, hle⟩
      have hle1 : z1 ≤ z := csInf_le hS0_bdd hmem
      linarith [hz.2]
    -- By continuity at z1, u z1 = 0
    have hS_cont_z1 : ContinuousAt (fun z => x0 z ^ 2 + x1 z ^ 2) z1 :=
      ((hx0 z1 hz1_mem).continuousAt.pow 2).add ((hx1 z1 hz1_mem).continuousAt.pow 2)
    have hu_z1_le : x0 z1 ^ 2 + x1 z1 ^ 2 ≤ 0 := by
      by_contra hgt
      push Not at hgt
      rcases Metric.continuousAt_iff.mp hS_cont_z1 ((x0 z1 ^ 2 + x1 z1 ^ 2) / 2) (half_pos hgt) with
        ⟨η, hη_pos, hη⟩
      obtain ⟨z, hzS, hz_lt⟩ := Real.lt_sInf_add_pos hS0_ne hη_pos
      have hz_ge : z1 ≤ z := csInf_le hS0_bdd hzS
      have hdist : dist z z1 < η := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz_ge)]
        have : z < z1 + η := hz_lt
        linarith
      have h2 := hη hdist
      rw [Real.dist_eq, abs_lt] at h2
      have hzs_le : x0 z ^ 2 + x1 z ^ 2 ≤ 0 := hzS.2
      linarith
    have hu_z1_zero : u z1 = 0 := by
      have h0 : x0 z1 ^ 2 + x1 z1 ^ 2 = 0 := le_antisymm hu_z1_le (by positivity)
      simp [u, h0]
    -- Yet on (a, z1), u ≥ hbar, so taking z → z1- gives 0 = u z1 ≥ hbar z1 > 0!
    have hge_lt := (hW_and_ratio z1 ⟨hz1_gt, hz1_le⟩ hpos_lt).2
    have hseq : Tendsto (fun n : ℕ => z1 - (z1 - a) / ((n : ℝ) + 2)) atTop (𝓝 z1) := by
      have hinv : Tendsto (fun n : ℕ => (z1 - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub hinv
    have hu_lim1 : Tendsto (fun n : ℕ => u (z1 - (z1 - a) / ((n : ℝ) + 2))) atTop (𝓝 (u z1)) :=
      (hS_cont_z1.sqrt).tendsto.comp hseq
    have hhb_lim1 : Tendsto (fun n : ℕ => hbar (z1 - (z1 - a) / ((n : ℝ) + 2))) atTop (𝓝 (hbar z1)) :=
      ((by fun_prop : Continuous hbar).continuousAt).tendsto.comp hseq
    have hle_z1 : hbar z1 ≤ u z1 := by
      refine le_of_tendsto_of_tendsto hhb_lim1 hu_lim1 (Filter.Eventually.of_forall fun n => ?_)
      have hsub_pos : 0 < (z1 - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hz1_gt) (by positivity)
      have hsub_lt : (z1 - a) / ((n : ℝ) + 2) < z1 - a :=
        (div_lt_iff₀ (by positivity)).mpr (by nlinarith [sub_pos.mpr hz1_gt])
      exact hge_lt _ ⟨by linarith, by linarith⟩
    linarith [hhb_pos z1 ⟨hz1_gt, hz1_le⟩]
  -- Step 2: Conclude u ≥ hbar on all of (a, b]
  have hWr := hW_and_ratio b ⟨hab, le_rfl⟩ (fun z hz => hpos_all z ⟨hz.1, hz.2.le⟩)
  have hge_all : ∀ z ∈ Ioc a b, hbar z ≤ u z := by
    intro z hz
    by_cases hzb : z = b
    · rw [hzb]
      have hS_cont_b : ContinuousAt (fun t => x0 t ^ 2 + x1 t ^ 2) b :=
        ((hx0 b (right_mem_Icc.mpr hab.le)).continuousAt.pow 2).add
        ((hx1 b (right_mem_Icc.mpr hab.le)).continuousAt.pow 2)
      have hseq : Tendsto (fun n : ℕ => b - (b - a) / ((n : ℝ) + 2)) atTop (𝓝 b) := by
        have hinv : Tendsto (fun n : ℕ => (b - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub hinv
      refine le_of_tendsto_of_tendsto
        (((by fun_prop : Continuous hbar).continuousAt).tendsto.comp hseq)
        ((hS_cont_b.sqrt).tendsto.comp hseq)
        (Filter.Eventually.of_forall fun n => ?_)
      have hsub_pos : 0 < (b - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hab) (by positivity)
      have hsub_lt : (b - a) / ((n : ℝ) + 2) < b - a :=
        (div_lt_iff₀ (by positivity)).mpr (by nlinarith [sub_pos.mpr hab])
      exact hWr.2 _ ⟨by linarith, by linarith⟩
    · exact hWr.2 z ⟨hz.1, lt_of_le_of_ne hz.2 hzb⟩
  refine ⟨fun z hz => ⟨hge_all z hz, hpos_all z hz⟩, fun hpi2 => ?_⟩
  -- Step 3: When s*(b-a) ≤ π/2, hbar' ≥ 0 on (a, b), so u' ≥ hbar' ≥ 0, giving (x0')^2 + (x1')^2 ≥ (hbar')^2
  have hpt_ioo : ∀ z ∈ Ioo a b, (hbar' z) ^ 2 ≤ x0' z ^ 2 + x1' z ^ 2 := by
    intro z hz
    have hzab : z ∈ Icc a b := ⟨hz.1.le, hz.2.le⟩
    have hrad := lab_vector_radial_inequality hp0 (hode0 z hzab) (hode1 z hzab)
      (hbound z hzab) (hpos_all z ⟨hz.1, hz.2.le⟩) (hx0 z hzab) (hx1 z hzab) (hx0' z hzab) (hx1' z hzab)
    have hW_z : 0 ≤ W z := hWr.1 z hz
    have hhb_z : 0 < hbar z := hhb_pos z ⟨hz.1, hz.2.le⟩
    have hge_z : hbar z ≤ u z := hWr.2 z hz
    have hhb'_nn : 0 ≤ hbar' z := by
      simp only [hbar']
      refine mul_nonneg hw.le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
      · have : 0 ≤ s * (z - a) := mul_nonneg hs_pos.le (sub_nonneg.mpr hz.1.le)
        linarith [Real.pi_pos]
      · have : s * (z - a) ≤ s * (b - a) := mul_le_mul_of_nonneg_left (by linarith [hz.2]) hs_pos.le
        linarith
    have hu'_ge : hbar' z ≤ u' z := by
      have hmul : hbar' z * hbar z ≤ u' z * hbar z := by
        have : hbar' z * hbar z ≤ u z * hbar' z := by nlinarith
        simp only [W] at hW_z
        linarith
      exact le_of_mul_le_mul_right hmul hhb_z
    exact le_trans (pow_le_pow_left₀ hhb'_nn hu'_ge 2) hrad.2.2.2
  -- Extend pointwise inequality to endpoints a and b by continuity
  have hpt_icc : ∀ z ∈ Icc a b, (hbar' z) ^ 2 ≤ x0' z ^ 2 + x1' z ^ 2 := by
    intro z hz
    by_cases hza : z = a
    · subst hza; simp [hbar', hw_sq]
    · by_cases hzb : z = b
      · rw [hzb]
        have hseq : Tendsto (fun n : ℕ => b - (b - a) / ((n : ℝ) + 2)) atTop (𝓝[Icc a b] b) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
          · have hinv : Tendsto (fun n : ℕ => (b - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa using tendsto_const_nhds.sub hinv
          · have hsub_pos : 0 < (b - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hab) (by positivity)
            have hsub_lt : (b - a) / ((n : ℝ) + 2) < b - a :=
              (div_lt_iff₀ (by positivity)).mpr (by nlinarith [sub_pos.mpr hab])
            exact ⟨by linarith, by linarith⟩
        have hlim1 : Tendsto (fun n : ℕ => (hbar' (b - (b - a) / ((n : ℝ) + 2))) ^ 2)
            atTop (𝓝 ((hbar' b) ^ 2)) :=
          (((by fun_prop : Continuous fun t => (hbar' t) ^ 2).continuousWithinAt)).tendsto.comp hseq
        have hlim2 : Tendsto (fun n : ℕ => x0' (b - (b - a) / ((n : ℝ) + 2)) ^ 2 +
            x1' (b - (b - a) / ((n : ℝ) + 2)) ^ 2) atTop (𝓝 (x0' b ^ 2 + x1' b ^ 2)) :=
          (((hx0'_cont.pow 2).add (hx1'_cont.pow 2)) b (right_mem_Icc.mpr hab.le)).tendsto.comp hseq
        refine le_of_tendsto_of_tendsto hlim1 hlim2 (Filter.Eventually.of_forall fun n => ?_)
        have hsub_pos : 0 < (b - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hab) (by positivity)
        have hsub_lt : (b - a) / ((n : ℝ) + 2) < b - a :=
          (div_lt_iff₀ (by positivity)).mpr (by nlinarith [sub_pos.mpr hab])
        exact hpt_ioo _ ⟨by linarith, by linarith⟩
      · exact hpt_ioo z ⟨lt_of_le_of_ne hz.1 (Ne.symm hza), lt_of_le_of_ne hz.2 hzb⟩
  have i1 : IntervalIntegrable (fun z => (hbar' z) ^ 2) volume a b :=
    ((by fun_prop : Continuous fun z => (hbar' z) ^ 2).continuousOn).intervalIntegrable_of_Icc hab.le
  have i2 : IntervalIntegrable (fun z => x0' z ^ 2 + x1' z ^ 2) volume a b :=
    ((hx0'_cont.pow 2).add (hx1'_cont.pow 2)).intervalIntegrable_of_Icc hab.le
  have hint := intervalIntegral.integral_mono_on hab.le i1 i2 hpt_icc
  have hrew : (fun z => (hbar' z) ^ 2) = fun z => w ^ 2 * (Real.cos (s * (z - a))) ^ 2 := by
    funext z; simp only [hbar']; ring
  rw [hrew, intervalIntegral.integral_const_mul] at hint
  exact hint

/-! ### Main Theorems of Law 2 -/

/-- Theorem 4.1(i), symplectic Wronskian conservation:
for the axial-ray matrix `X` (`X(z_o) = 0, X'(z_o) = I₂, X(z_i) = 0`) and field-ray matrix `Y`
(`Y(z_o) = I₂, Y'(z_o) = 0`) solving Eq. `eq:lab_ode`, the canonical Wronskian
`Yᵀ P_X - P_Yᵀ X` is constant (`= p₀ I₂`), giving `Y(z_i)ᵀ X'(z_i) = I₂`, i.e., `M⁻¹ = X'(z_i)ᵀ`. -/
theorem law2_symplectic_magnification
    {z_o z_i p0 q : ℝ} (hzi : z_o < z_i) (hp0 : p0 ≠ 0)
    {B B' : ℝ → ℝ} {G X X' X'' Y Y' Y'' : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB : ∀ z ∈ Icc z_o z_i, HasDerivAt B (B' z) z)
    (hG_symm : ∀ z ∈ Icc z_o z_i, (G z)ᵀ = G z)
    (hX : ∀ z ∈ Icc z_o z_i, ∀ i j, HasDerivAt (fun t => X t i j) (X' z i j) z)
    (hX' : ∀ z ∈ Icc z_o z_i, ∀ i j, HasDerivAt (fun t => X' t i j) (X'' z i j) z)
    (hY : ∀ z ∈ Icc z_o z_i, ∀ i j, HasDerivAt (fun t => Y t i j) (Y' z i j) z)
    (hY' : ∀ z ∈ Icc z_o z_i, ∀ i j, HasDerivAt (fun t => Y' t i j) (Y'' z i j) z)
    (hodeX : ∀ z ∈ Icc z_o z_i,
      p0 • X'' z + (q * B z) • (JMat * X' z) + ((1 / 2 : ℝ) * q * B' z) • (JMat * X z) +
      q • (G z * X z) = 0)
    (hodeY : ∀ z ∈ Icc z_o z_i,
      p0 • Y'' z + (q * B z) • (JMat * Y' z) + ((1 / 2 : ℝ) * q * B' z) • (JMat * Y z) +
      q • (G z * Y z) = 0)
    (hXzo : X z_o = 0) (hX'zo : X' z_o = 1) (hYzo : Y z_o = 1) (hXzi : X z_i = 0) :
    (Y z_i)ᵀ * X' z_i = 1 := by
  ext i j
  set W := fun z =>
    p0 * (Y z 0 i * X' z 0 j + Y z 1 i * X' z 1 j - Y' z 0 i * X z 0 j - Y' z 1 i * X z 1 j) +
    q * B z * (Y z 1 i * X z 0 j - Y z 0 i * X z 1 j)
  have hW_deriv : ∀ z ∈ Icc z_o z_i, HasDerivAt W 0 z := by
    intro z hz
    have h1 := ((((hY z hz 0 i).mul (hX' z hz 0 j)).add ((hY z hz 1 i).mul (hX' z hz 1 j))).sub
      ((hY' z hz 0 i).mul (hX z hz 0 j))).sub ((hY' z hz 1 i).mul (hX z hz 1 j)) |>.const_mul p0
    have h2 := ((hB z hz).const_mul q).mul
      (((hY z hz 1 i).mul (hX z hz 0 j)).sub ((hY z hz 0 i).mul (hX z hz 1 j)))
    have hsum := h1.add h2
    have hX0 := congr_fun (congr_fun (hodeX z hz) 0) j
    have hX1 := congr_fun (congr_fun (hodeX z hz) 1) j
    have hY0 := congr_fun (congr_fun (hodeY z hz) 0) i
    have hY1 := congr_fun (congr_fun (hodeY z hz) 1) i
    have hGs : G z 1 0 = G z 0 1 := by
      have := congr_fun (congr_fun (hG_symm z hz) 0) 1
      simpa [Matrix.transpose_apply] using this
    simp only [JMat, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.zero_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, zero_mul, one_mul, neg_mul, zero_add, add_zero] at hX0 hX1 hY0 hY1
    have hzero :
        p0 * (((Y' z 0 i * X' z 0 j + Y z 0 i * X'' z 0 j) +
            (Y' z 1 i * X' z 1 j + Y z 1 i * X'' z 1 j) -
            (Y'' z 0 i * X z 0 j + Y' z 0 i * X' z 0 j)) -
            (Y'' z 1 i * X z 1 j + Y' z 1 i * X' z 1 j)) +
        (q * B' z * (Y z 1 i * X z 0 j - Y z 0 i * X z 1 j) +
          q * B z * ((Y' z 1 i * X z 0 j + Y z 1 i * X' z 0 j) -
            (Y' z 0 i * X z 1 j + Y z 0 i * X' z 1 j))) = 0 := by
      linear_combination Y z 0 i * hX0 + Y z 1 i * hX1 - X z 0 j * hY0 - X z 1 j * hY1 +
        q * (Y z 0 i * X z 1 j - Y z 1 i * X z 0 j) * hGs
    convert hsum using 1
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    exact hzero.symm
  have hconst : W z_i = W z_o := by
    have hm1 : MonotoneOn W (Icc z_o z_i) :=
      monotoneOn_of_deriv_nonneg (convex_Icc z_o z_i)
        (fun z hz => (hW_deriv z hz).continuousAt.continuousWithinAt)
        (fun z hz => by rw [interior_Icc] at hz; exact (hW_deriv z ⟨hz.1.le, hz.2.le⟩).differentiableAt.differentiableWithinAt)
        (fun z hz => by rw [interior_Icc] at hz; rw [(hW_deriv z ⟨hz.1.le, hz.2.le⟩).deriv])
    have hm2 : AntitoneOn W (Icc z_o z_i) :=
      antitoneOn_of_deriv_nonpos (convex_Icc z_o z_i)
        (fun z hz => (hW_deriv z hz).continuousAt.continuousWithinAt)
        (fun z hz => by rw [interior_Icc] at hz; exact (hW_deriv z ⟨hz.1.le, hz.2.le⟩).differentiableAt.differentiableWithinAt)
        (fun z hz => by rw [interior_Icc] at hz; rw [(hW_deriv z ⟨hz.1.le, hz.2.le⟩).deriv])
    exact le_antisymm
      (hm2 (left_mem_Icc.mpr hzi.le) (right_mem_Icc.mpr hzi.le) hzi.le)
      (hm1 (left_mem_Icc.mpr hzi.le) (right_mem_Icc.mpr hzi.le) hzi.le)
  have hWzi : W z_i = p0 * ((Y z_i)ᵀ * X' z_i) i j := by
    simp only [W, hXzi, Matrix.zero_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    ring
  have hWzo : W z_o = p0 * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    simp only [W, hXzo, hX'zo, hYzo, Matrix.zero_apply]
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 i * (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 j +
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 i * (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 j =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
      fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
    linarith [show p0 * ((1 : Matrix (Fin 2) (Fin 2) ℝ) 0 i * (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 j +
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 i * (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 j) =
        p0 * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j by rw [h1]]
  rw [hWzi, hWzo] at hconst
  exact mul_left_cancel₀ hp0 hconst

/-- Theorem 4.1(i), Eq. `eq:Cc_mat_id`: Exact symmetric positive-definite Dirichlet matrix identity.
From the differentiated ray equation `ℒ_{p₀}[Ẋ] = p₀ X''` with `X(z_o) = X(z_i) = Ẋ(z_o) = 0`,
`-(1/2) X'(z_i)ᵀ Ẋ(z_i) = CcMagMatrix X' z_o z_i`, which is symmetric and strictly positive definite. -/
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
    Cc.PosDef := by
  dsimp only
  have hid : -(1 / 2 : ℝ) • ((X' z_i)ᵀ * Xdot z_i) = CcMagMatrix X' z_o z_i := by
    ext i j
    set F := fun z =>
      p0 * (X z 0 i * Xdot' z 0 j + X z 1 i * Xdot' z 1 j -
            X' z 0 i * Xdot z 0 j - X' z 1 i * Xdot z 1 j +
            X z 0 i * X' z 0 j + X z 1 i * X' z 1 j) +
      q * B z * (X z 1 i * Xdot z 0 j - X z 0 i * Xdot z 1 j)
    have hF_deriv : ∀ z ∈ Set.uIcc z_o z_i,
        HasDerivAt F (p0 * (((X' z)ᵀ * X' z) i j)) z := by
      intro z hz
      rw [Set.uIcc_of_le hzi.le] at hz
      have h1 := ((((((hX z hz 0 i).mul (hXd' z hz 0 j)).add ((hX z hz 1 i).mul (hXd' z hz 1 j))).sub
        ((hX' z hz 0 i).mul (hXd z hz 0 j))).sub ((hX' z hz 1 i).mul (hXd z hz 1 j))).add
        ((hX z hz 0 i).mul (hX' z hz 0 j))).add ((hX z hz 1 i).mul (hX' z hz 1 j)) |>.const_mul p0
      have h2 := ((hB z hz).const_mul q).mul
        (((hX z hz 1 i).mul (hXd z hz 0 j)).sub ((hX z hz 0 i).mul (hXd z hz 1 j)))
      have hsum := h1.add h2
      have hX0 := congr_fun (congr_fun (hodeX z hz) 0) i
      have hX1 := congr_fun (congr_fun (hodeX z hz) 1) i
      have hXd0 := congr_fun (congr_fun (hodeXd z hz) 0) j
      have hXd1 := congr_fun (congr_fun (hodeXd z hz) 1) j
      have hGs : G z 1 0 = G z 0 1 := by
        have := congr_fun (congr_fun (hG_symm z hz) 0) 1
        simpa [Matrix.transpose_apply] using this
      simp only [JMat, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.zero_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, zero_mul, one_mul, neg_mul, zero_add, add_zero]
        at hX0 hX1 hXd0 hXd1
      convert hsum using 1
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two]
      linear_combination X z 0 i * hXd0 + X z 1 i * hXd1 + Xdot z 0 j * hX0 + Xdot z 1 j * hX1 -
        q * (X z 0 i * Xdot z 1 j - X z 1 i * Xdot z 0 j) * hGs
    have hint : IntervalIntegrable (fun z => p0 * (((X' z)ᵀ * X' z) i j)) volume z_o z_i := by
      have hc : ContinuousOn (fun z => p0 * (((X' z)ᵀ * X' z) i j)) (Icc z_o z_i) := by
        have heq : (fun z => p0 * (((X' z)ᵀ * X' z) i j)) =
            fun z => p0 * (X' z 0 i * X' z 0 j + X' z 1 i * X' z 1 j) := by
          funext z; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
        rw [heq]
        exact continuousOn_const.mul
          (((hX'_cont 0 i).mul (hX'_cont 0 j)).add ((hX'_cont 1 i).mul (hX'_cont 1 j)))
      exact hc.intervalIntegrable_of_Icc hzi.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint
    rw [intervalIntegral.integral_const_mul] at hftc
    have hFzi : F z_i = -p0 * ((X' z_i)ᵀ * Xdot z_i) i j := by
      simp only [F, hXzi, Matrix.zero_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
      ring
    have hFzo : F z_o = 0 := by
      simp only [F, hXzo, hXdzo, Matrix.zero_apply]; ring
    rw [hFzi, hFzo, sub_zero] at hftc
    have hcancel : -((X' z_i)ᵀ * Xdot z_i) i j = ∫ z in z_o..z_i, ((X' z)ᵀ * X' z) i j :=
      mul_left_cancel₀ hp0 (by linarith)
    simp only [CcMagMatrix, matIntegral, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    linarith
  have hsymm : (CcMagMatrix X' z_o z_i)ᵀ = CcMagMatrix X' z_o z_i := by
    ext i j
    simp only [CcMagMatrix, matIntegral, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul]
    congr 1
    refine intervalIntegral.integral_congr fun z _ => ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    ring
  have hposdef : (CcMagMatrix X' z_o z_i).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hsymm,
      fun v hv => ?_⟩
    simp only [star_trivial]
    rw [dotProduct_CcMag_mulVec hzi.le hX'_cont v]
    have hcont : ContinuousOn (fun z => (X' z *ᵥ v) 0 ^ 2 + (X' z *ᵥ v) 1 ^ 2) (Icc z_o z_i) := by
      have heq : (fun z => (X' z *ᵥ v) 0 ^ 2 + (X' z *ᵥ v) 1 ^ 2) =
          fun z => (X' z 0 0 * v 0 + X' z 0 1 * v 1) ^ 2 + (X' z 1 0 * v 0 + X' z 1 1 * v 1) ^ 2 := by
        funext z; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [heq]
      exact ((((hX'_cont 0 0).mul continuousOn_const).add
        ((hX'_cont 0 1).mul continuousOn_const)).pow 2).add
        ((((hX'_cont 1 0).mul continuousOn_const).add
          ((hX'_cont 1 1).mul continuousOn_const)).pow 2)
    have hpos_zo : 0 < (X' z_o *ᵥ v) 0 ^ 2 + (X' z_o *ᵥ v) 1 ^ 2 := by
      rw [hX'zo, Matrix.one_mulVec]
      by_contra hle
      push Not at hle
      have h0 : v 0 = 0 ∧ v 1 = 0 :=
        ⟨by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)],
         by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]⟩
      apply hv; ext i; fin_cases i <;> simp [h0]
    exact mul_pos (by norm_num)
      (intervalIntegral.integral_pos hzi hcont (fun _ _ => by positivity)
        ⟨z_o, left_mem_Icc.mpr hzi.le, hpos_zo⟩)
  exact ⟨hid, hsymm, hposdef⟩

/-- Theorem 4.1(ii), shielded working-distance Loewner floor:
if `X' ≡ I₂` on `[z_o, z_o + d_o]` and `X' ≡ X'(z_i)` on `[z_i - d_i, z_i]` with
`d_o ≥ 0, d_i ≥ 0, d_o + d_i ≤ z_i - z_o`, then
`C_c ⪰ (1/2) (d_o I₂ + d_i M⁻¹ M⁻ᵀ)` where `M⁻¹ = X'(z_i)ᵀ`. -/
theorem law2_shielded_working_distance
    {z_o z_i d_o d_i : ℝ} (hdo : 0 ≤ d_o) (hdi : 0 ≤ d_i) (hsum : d_o + d_i ≤ z_i - z_o)
    {X' : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hX'_cont : ∀ i j, ContinuousOn (fun z => X' z i j) (Icc z_o z_i))
    (hleft : ∀ z ∈ Icc z_o (z_o + d_o), X' z = 1)
    (hright : ∀ z ∈ Icc (z_i - d_i) z_i, X' z = X' z_i) :
    LoewnerGE (CcMagMatrix X' z_o z_i)
      ((1 / 2 : ℝ) • (d_o • (1 : Matrix (Fin 2) (Fin 2) ℝ) + d_i • ((X' z_i)ᵀ * X' z_i))) := by
  unfold LoewnerGE
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hzi : z_o ≤ z_i := by linarith
  have hsymm : (CcMagMatrix X' z_o z_i -
      (1 / 2 : ℝ) • (d_o • (1 : Matrix (Fin 2) (Fin 2) ℝ) + d_i • ((X' z_i)ᵀ * X' z_i))).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [CcMagMatrix, matIntegral, Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have h1 : (∫ z in z_o..z_i, ((X' z)ᵀ * X' z) j i) = ∫ z in z_o..z_i, ((X' z)ᵀ * X' z) i j :=
      intervalIntegral.integral_congr fun z _ => by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]; ring
    have h2 : (1 : Matrix (Fin 2) (Fin 2) ℝ) j i = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
      fin_cases i <;> fin_cases j <;> simp
    have h3 : ((X' z_i)ᵀ * X' z_i) j i = ((X' z_i)ᵀ * X' z_i) i j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]; ring
    rw [h1, h2, h3]
  refine ⟨hsymm, fun v => ?_⟩
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
  rw [dotProduct_CcMag_mulVec hzi hX'_cont v]
  set f := fun z => (X' z *ᵥ v) 0 ^ 2 + (X' z *ᵥ v) 1 ^ 2
  have hf_cont : ContinuousOn f (Icc z_o z_i) := by
    have heq : f = fun z =>
        (X' z 0 0 * v 0 + X' z 0 1 * v 1) ^ 2 + (X' z 1 0 * v 0 + X' z 1 1 * v 1) ^ 2 := by
      funext z; simp only [f, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq]
    exact ((((hX'_cont 0 0).mul continuousOn_const).add
      ((hX'_cont 0 1).mul continuousOn_const)).pow 2).add
      ((((hX'_cont 1 0).mul continuousOn_const).add
        ((hX'_cont 1 1).mul continuousOn_const)).pow 2)
  have h1 : z_o ≤ z_o + d_o := by linarith
  have h2 : z_o + d_o ≤ z_i - d_i := by linarith
  have h3 : z_i - d_i ≤ z_i := by linarith
  have i1 : IntervalIntegrable f volume z_o (z_o + d_o) :=
    (hf_cont.mono (Icc_subset_Icc_right (le_trans h2 h3))).intervalIntegrable_of_Icc h1
  have i2 : IntervalIntegrable f volume (z_o + d_o) (z_i - d_i) :=
    (hf_cont.mono (Icc_subset_Icc h1 h3)).intervalIntegrable_of_Icc h2
  have i3 : IntervalIntegrable f volume (z_i - d_i) z_i :=
    (hf_cont.mono (Icc_subset_Icc_left (le_trans h1 h2))).intervalIntegrable_of_Icc h3
  have hmid : 0 ≤ ∫ z in (z_o + d_o)..(z_i - d_i), f z :=
    intervalIntegral.integral_nonneg h2 fun _ _ => by positivity
  have hL : ∫ z in z_o..(z_o + d_o), f z = d_o * (v 0 ^ 2 + v 1 ^ 2) := by
    have hc : ∫ z in z_o..(z_o + d_o), f z = ∫ _ in z_o..(z_o + d_o), (v 0 ^ 2 + v 1 ^ 2) :=
      intervalIntegral.integral_congr fun z hz => by
        rw [Set.uIcc_of_le h1] at hz
        simp only [f, hleft z hz, Matrix.one_mulVec]
    rw [hc, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hR : ∫ z in (z_i - d_i)..z_i, f z = d_i * ((X' z_i *ᵥ v) 0 ^ 2 + (X' z_i *ᵥ v) 1 ^ 2) := by
    have hc : ∫ z in (z_i - d_i)..z_i, f z =
        ∫ _ in (z_i - d_i)..z_i, ((X' z_i *ᵥ v) 0 ^ 2 + (X' z_i *ᵥ v) 1 ^ 2) :=
      intervalIntegral.integral_congr fun z hz => by
        rw [Set.uIcc_of_le h3] at hz
        simp only [f, hright z hz]
    rw [hc, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hsplit : (∫ z in z_o..(z_o + d_o), f z) + (∫ z in (z_i - d_i)..z_i, f z) ≤
      ∫ z in z_o..z_i, f z := by
    have ha1 := intervalIntegral.integral_add_adjacent_intervals i1 i2
    have ha2 := intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3
    linarith
  have hrhs : dotProduct v (((1 / 2 : ℝ) • (d_o • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      d_i • ((X' z_i)ᵀ * X' z_i))) *ᵥ v) =
      (1 / 2 : ℝ) * (d_o * (v 0 ^ 2 + v 1 ^ 2) +
        d_i * ((X' z_i *ᵥ v) 0 ^ 2 + (X' z_i *ᵥ v) 1 ^ 2)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_two, smul_eq_mul]
    norm_num; ring
  rw [hrhs]
  linarith

/-- Theorem 4.1(iii), radial Sturm differential inequality in the Larmor frame:
if `r'' + M_Lar r = 0` with `vᵀ M_Lar v ≤ Λ_max ‖v‖²` and `u(z) = ‖r(z)‖ > 0`,
then `u'' ≥ -Λ_max u` and `(u')² ≤ ‖r'‖²`. -/
theorem law2_larmor_radial_inequality
    {Λmax : ℝ} {z : ℝ}
    {x0 x1 x0' x1' r0 r1 r0' r1' r0'' r1'' : ℝ → ℝ}
    {M_Lar : Matrix (Fin 2) (Fin 2) ℝ}
    (hM_bound : ∀ v : Fin 2 → ℝ, dotProduct v (M_Lar *ᵥ v) ≤ Λmax * dotProduct v v)
    (hode0 : r0'' z + (M_Lar 0 0 * r0 z + M_Lar 0 1 * r1 z) = 0)
    (hode1 : r1'' z + (M_Lar 1 0 * r0 z + M_Lar 1 1 * r1 z) = 0)
    (_hnorm_eq : x0 z ^ 2 + x1 z ^ 2 = r0 z ^ 2 + r1 z ^ 2)
    (hr_pos : 0 < r0 z ^ 2 + r1 z ^ 2)
    (_hderiv_x0 : HasDerivAt x0 (x0' z) z) (_hderiv_x1 : HasDerivAt x1 (x1' z) z)
    (hderiv_r0 : HasDerivAt r0 (r0' z) z) (hderiv_r1 : HasDerivAt r1 (r1' z) z)
    (hderiv_r0' : HasDerivAt r0' (r0'' z) z) (hderiv_r1' : HasDerivAt r1' (r1'' z) z) :
    let u := fun t => Real.sqrt (r0 t ^ 2 + r1 t ^ 2)
    let u' := fun t => (r0 t * r0' t + r1 t * r1' t) / Real.sqrt (r0 t ^ 2 + r1 t ^ 2)
    let u''_val := ((r0' z ^ 2 + r1' z ^ 2 + r0 z * r0'' z + r1 z * r1'' z) * (r0 z ^ 2 + r1 z ^ 2) -
      (r0 z * r0' z + r1 z * r1' z) ^ 2) / ((r0 z ^ 2 + r1 z ^ 2) * Real.sqrt (r0 z ^ 2 + r1 z ^ 2))
    HasDerivAt u (u' z) z ∧
    HasDerivAt u' u''_val z ∧
    -Λmax * u z ≤ u''_val ∧
    (u' z) ^ 2 ≤ r0' z ^ 2 + r1' z ^ 2 := by
  dsimp only
  set S := r0 z ^ 2 + r1 z ^ 2
  have hS : 0 < S := hr_pos
  have hsqS : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS
  have hdS : HasDerivAt (fun t => r0 t ^ 2 + r1 t ^ 2) (2 * (r0 z * r0' z + r1 z * r1' z)) z := by
    have h1 := (hderiv_r0.pow 2).add (hderiv_r1.pow 2)
    have hval : (2 : ℕ) * r0 z ^ (2 - 1) * r0' z + (2 : ℕ) * r1 z ^ (2 - 1) * r1' z =
        2 * (r0 z * r0' z + r1 z * r1' z) := by push_cast; ring
    rwa [hval] at h1
  have hdu : HasDerivAt (fun t => Real.sqrt (r0 t ^ 2 + r1 t ^ 2))
      ((r0 z * r0' z + r1 z * r1' z) / Real.sqrt S) z := by
    have h1 := hasDerivAt_sqrt_pos hdS hS
    have hval : 2 * (r0 z * r0' z + r1 z * r1' z) / (2 * Real.sqrt S) =
        (r0 z * r0' z + r1 z * r1' z) / Real.sqrt S := by field_simp [hsqS.ne']
    rwa [hval] at h1
  have hdnum : HasDerivAt (fun t => r0 t * r0' t + r1 t * r1' t)
      (r0' z ^ 2 + r1' z ^ 2 + r0 z * r0'' z + r1 z * r1'' z) z := by
    have h1 := (hderiv_r0.mul hderiv_r0').add (hderiv_r1.mul hderiv_r1')
    have hval : (r0' z * r0' z + r0 z * r0'' z) + (r1' z * r1' z + r1 z * r1'' z) =
        r0' z ^ 2 + r1' z ^ 2 + r0 z * r0'' z + r1 z * r1'' z := by ring
    rwa [hval] at h1
  have hdu' : HasDerivAt
      (fun t => (r0 t * r0' t + r1 t * r1' t) / Real.sqrt (r0 t ^ 2 + r1 t ^ 2))
      (((r0' z ^ 2 + r1' z ^ 2 + r0 z * r0'' z + r1 z * r1'' z) * S -
        (r0 z * r0' z + r1 z * r1' z) ^ 2) / (S * Real.sqrt S)) z := by
    have h1 := hdnum.div hdu hsqS.ne'
    have hval : ((r0' z ^ 2 + r1' z ^ 2 + r0 z * r0'' z + r1 z * r1'' z) * Real.sqrt S -
        (r0 z * r0' z + r1 z * r1' z) * ((r0 z * r0' z + r1 z * r1' z) / Real.sqrt S)) /
        (Real.sqrt S) ^ 2 =
        ((r0' z ^ 2 + r1' z ^ 2 + r0 z * r0'' z + r1 z * r1'' z) * S -
          (r0 z * r0' z + r1 z * r1' z) ^ 2) / (S * Real.sqrt S) := by
      have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS.le
      field_simp [hS.ne', hsqS.ne']
      rw [hsq]; ring
    rwa [hval] at h1
  refine ⟨hdu, hdu', ?_, ?_⟩
  · have hMv := hM_bound ![r0 z, r1 z]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hMv
    have hrr'' : -Λmax * S ≤ r0 z * r0'' z + r1 z * r1'' z := by
      have heq : r0 z * r0'' z + r1 z * r1'' z =
          -(r0 z * (M_Lar 0 0 * r0 z + M_Lar 0 1 * r1 z) +
            r1 z * (M_Lar 1 0 * r0 z + M_Lar 1 1 * r1 z)) := by
        linear_combination r0 z * hode0 + r1 z * hode1
      simp only [S] at *
      linarith
    have hnum_ge : -Λmax * S ^ 2 ≤
        (r0' z ^ 2 + r1' z ^ 2 + r0 z * r0'' z + r1 z * r1'' z) * S -
          (r0 z * r0' z + r1 z * r1' z) ^ 2 := by
      have hcs : 0 ≤ (r0' z ^ 2 + r1' z ^ 2) * S - (r0 z * r0' z + r1 z * r1' z) ^ 2 := by
        nlinarith [sq_nonneg (r1 z * r0' z - r0 z * r1' z)]
      nlinarith
    rw [le_div_iff₀ (mul_pos hS hsqS)]
    have hlhs : (-Λmax * Real.sqrt S) * (S * Real.sqrt S) = -Λmax * S ^ 2 := by
      have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS.le
      calc (-Λmax * Real.sqrt S) * (S * Real.sqrt S) = -Λmax * (S * Real.sqrt S ^ 2) := by ring
        _ = -Λmax * S ^ 2 := by rw [hsq]; ring
    nlinarith [hlhs, hnum_ge]
  · rw [div_pow, Real.sq_sqrt hS.le, div_le_iff₀ hS]
    nlinarith [sq_nonneg (r1 z * r0' z - r0 z * r1' z)]

/-- Helper: extract 2D vector ODE from the `2 × 2` matrix ODE for a fixed initial direction `v`. -/
private lemma matrix_ode_to_vec_ode
    {p0 q : ℝ} {B B' g1 g2 : ℝ → ℝ} {X X' X'' : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {z : ℝ}
    (hode : p0 • X'' z + (q * B z) • (JMat * X' z) + ((1 / 2 : ℝ) * q * B' z) • (JMat * X z) +
      q • (quadMat (g1 z) (g2 z) * X z) = 0)
    (v : Fin 2 → ℝ) :
    (p0 * (X'' z *ᵥ v) 0 + q * B z * (-(X' z *ᵥ v) 1) +
      (1 / 2 : ℝ) * q * B' z * (-(X z *ᵥ v) 1) +
      q * (g1 z * (X z *ᵥ v) 0 - g2 z * (X z *ᵥ v) 1) = 0) ∧
    (p0 * (X'' z *ᵥ v) 1 + q * B z * (X' z *ᵥ v) 0 +
      (1 / 2 : ℝ) * q * B' z * (X z *ᵥ v) 0 +
      q * (-g2 z * (X z *ᵥ v) 0 - g1 z * (X z *ᵥ v) 1) = 0) := by
  have h00 := congr_fun (congr_fun hode 0) 0
  have h01 := congr_fun (congr_fun hode 0) 1
  have h10 := congr_fun (congr_fun hode 1) 0
  have h11 := congr_fun (congr_fun hode 1) 1
  simp only [JMat, quadMat, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.zero_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul, zero_mul, one_mul, neg_mul, zero_add, add_zero]
    at h00 h01 h10 h11
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  constructor
  · linear_combination v 0 * h00 + v 1 * h01
  · linear_combination v 0 * h10 + v 1 * h11

/-- Helper: exact quarter-period integral `∫_a^{a + π/(2s)} cos²(s(z-a)) dz = π / (4 s)`. -/
private lemma integral_cos_sq_quarter_period {a s : ℝ} (hs : 0 < s) :
    ∫ z in a..(a + Real.pi / (2 * s)), (Real.cos (s * (z - a))) ^ 2 = Real.pi / (4 * s) := by
  have hF : ∀ z ∈ Set.uIcc a (a + Real.pi / (2 * s)),
      HasDerivAt (fun t => (t - a) / 2 + Real.sin (2 * s * (t - a)) / (4 * s))
        ((Real.cos (s * (z - a))) ^ 2) z := by
    intro z _
    have h1 : HasDerivAt (fun t => (t - a) / 2) (1 / 2 : ℝ) z := by
      simpa using ((hasDerivAt_id z).sub_const a).div_const 2
    have hlin : HasDerivAt (fun t => 2 * s * (t - a)) (2 * s) z := by
      simpa using ((hasDerivAt_id z).sub_const a).const_mul (2 * s)
    have h2 : HasDerivAt (fun t => Real.sin (2 * s * (t - a)) / (4 * s))
        (Real.cos (2 * s * (z - a)) * (2 * s) / (4 * s)) z :=
      ((Real.hasDerivAt_sin (2 * s * (z - a))).comp z hlin).div_const (4 * s)
    have hsum := h1.add h2
    have hval : (1 / 2 : ℝ) + Real.cos (2 * s * (z - a)) * (2 * s) / (4 * s) =
        (Real.cos (s * (z - a))) ^ 2 := by
      have h2cos : Real.cos (2 * s * (z - a)) = 2 * (Real.cos (s * (z - a))) ^ 2 - 1 := by
        rw [show 2 * s * (z - a) = 2 * (s * (z - a)) by ring, Real.cos_two_mul]
      rw [h2cos]; field_simp [hs.ne']; ring
    rwa [hval] at hsum
  have hc : Continuous (fun z => (Real.cos (s * (z - a))) ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable _ _)]
  have harg : 2 * s * (a + Real.pi / (2 * s) - a) = Real.pi := by
    field_simp [hs.ne']; ring
  rw [harg, Real.sin_pi]
  simp only [sub_self, mul_zero, Real.sin_zero, zero_div, add_zero, sub_zero]
  field_simp [hs.ne']; ring

/-- Helper: elementary working-distance lower bound `d (1 - (1/3) Λ d²) ≤ ∫_a^{a+d} cos²(√Λ (z-a)) dz`. -/
private lemma integral_cos_sq_wd_lower {a d Λ : ℝ} (hd : 0 ≤ d) (hΛ : 0 < Λ) :
    d * (1 - (1 / 3 : ℝ) * Λ * d ^ 2) ≤
      ∫ z in a..(a + d), (Real.cos (Real.sqrt Λ * (z - a))) ^ 2 := by
  have hs_sq : Real.sqrt Λ ^ 2 = Λ := Real.sq_sqrt hΛ.le
  have hpt : ∀ z ∈ Icc a (a + d),
      1 - Λ * (z - a) ^ 2 ≤ (Real.cos (Real.sqrt Λ * (z - a))) ^ 2 := by
    intro z _
    have hsin : (Real.sin (Real.sqrt Λ * (z - a))) ^ 2 ≤ (Real.sqrt Λ * (z - a)) ^ 2 := by
      have h1 : |Real.sin (Real.sqrt Λ * (z - a))| ≤ |Real.sqrt Λ * (z - a)| :=
        Real.abs_sin_le_abs
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      simpa only [sq_abs] using h2
    have hsc := Real.sin_sq_add_cos_sq (Real.sqrt Λ * (z - a))
    rw [mul_pow, hs_sq] at hsin
    linarith
  have i1 : IntervalIntegrable (fun z => 1 - Λ * (z - a) ^ 2) volume a (a + d) :=
    (by fun_prop : Continuous fun z => 1 - Λ * (z - a) ^ 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun z => (Real.cos (Real.sqrt Λ * (z - a))) ^ 2) volume a (a + d) :=
    (by fun_prop : Continuous fun z => (Real.cos (Real.sqrt Λ * (z - a))) ^ 2).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on (by linarith) i1 i2 hpt
  have hval : ∫ z in a..(a + d), (1 - Λ * (z - a) ^ 2) = d * (1 - (1 / 3 : ℝ) * Λ * d ^ 2) := by
    have hF : ∀ z ∈ Set.uIcc a (a + d),
        HasDerivAt (fun t => (t - a) - (1 / 3 : ℝ) * Λ * (t - a) ^ 3) (1 - Λ * (z - a) ^ 2) z := by
      intro z _
      have h1 : HasDerivAt (fun t => t - a) 1 z := by simpa using (hasDerivAt_id z).sub_const a
      have h2 : HasDerivAt (fun t => (1 / 3 : ℝ) * Λ * (t - a) ^ 3)
          ((1 / 3 : ℝ) * Λ * ((3 : ℕ) * (z - a) ^ (3 - 1) * 1)) z :=
        (h1.pow 3).const_mul ((1 / 3 : ℝ) * Λ)
      have hsub := h1.sub h2
      have hv : 1 - (1 / 3 : ℝ) * Λ * ((3 : ℕ) * (z - a) ^ (3 - 1) * 1) =
          1 - Λ * (z - a) ^ 2 := by push_cast; ring
      rwa [hv] at hsub
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF i1]
    simp only [sub_self, add_sub_cancel_left]
    ring
  linarith

/-- Theorem 4.1(iii), Eq. `eq:Cc_loewner`: Universal 3D bore-saturation Loewner matrix floor
(immersed-inclusive):
`C_c ⪰ (π / (8 √Λ_max)) (I₂ + M⁻¹ M⁻ᵀ)` where `M⁻¹ = X'(z_i)ᵀ` and `Λ_max = κ_max² + 2 κ_max / R`. -/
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
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (X' z_i)ᵀ * X' z_i)) := by
  set Λ := lambdaMax kmax R
  have hΛ : 0 < Λ := by unfold Λ lambdaMax; positivity
  set s := Real.sqrt Λ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hΛ
  have hΛ_bound : ∀ z ∈ Icc z_o z_i,
      (q * B z / (2 * p0)) ^ 2 + |q| / p0 * quadrupoleStrength (g1 z) (g2 z) ≤ Λ := by
    intro z hz
    unfold Λ lambdaMax
    have h1 : (q * B z / (2 * p0)) ^ 2 ≤ kmax ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB_bound z hz) 2
    linarith [hg_bound z hz]
  unfold LoewnerGE
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hsymm : (CcMagMatrix X' z_o z_i -
      (Real.pi / (8 * s)) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (X' z_i)ᵀ * X' z_i)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [CcMagMatrix, matIntegral, Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have h1 : (∫ z in z_o..z_i, ((X' z)ᵀ * X' z) j i) = ∫ z in z_o..z_i, ((X' z)ᵀ * X' z) i j :=
      intervalIntegral.integral_congr fun z _ => by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]; ring
    have h2 : (1 : Matrix (Fin 2) (Fin 2) ℝ) j i = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
      fin_cases i <;> fin_cases j <;> simp
    have h3 : ((X' z_i)ᵀ * X' z_i) j i = ((X' z_i)ᵀ * X' z_i) i j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]; ring
    rw [h1, h2, h3]
  refine ⟨hsymm, fun v => ?_⟩
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
  rw [dotProduct_CcMag_mulVec hzi.le hX'_cont v]
  by_cases hv0 : v 0 ^ 2 + v 1 ^ 2 = 0
  · have hvz : v = 0 := by
      have h0 : v 0 = 0 ∧ v 1 = 0 :=
        ⟨by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)],
         by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]⟩
      ext i; fin_cases i <;> simp [h0]
    subst hvz
    simp
  have hw_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hv0)
  set x0 := fun z => (X z *ᵥ v) 0
  set x1 := fun z => (X z *ᵥ v) 1
  set x0' := fun z => (X' z *ᵥ v) 0
  set x1' := fun z => (X' z *ᵥ v) 1
  set x0'' := fun z => (X'' z *ᵥ v) 0
  set x1'' := fun z => (X'' z *ᵥ v) 1
  have hx0_d : ∀ z ∈ Icc z_o z_i, HasDerivAt x0 (x0' z) z := fun z hz => by
    have h1 := ((hX z hz 0 0).mul_const (v 0)).add ((hX z hz 0 1).mul_const (v 1))
    convert h1 using 1
    · funext t; simp only [x0, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp only [x0', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx1_d : ∀ z ∈ Icc z_o z_i, HasDerivAt x1 (x1' z) z := fun z hz => by
    have h1 := ((hX z hz 1 0).mul_const (v 0)).add ((hX z hz 1 1).mul_const (v 1))
    convert h1 using 1
    · funext t; simp only [x1, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp only [x1', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx0'_d : ∀ z ∈ Icc z_o z_i, HasDerivAt x0' (x0'' z) z := fun z hz => by
    have h1 := ((hX' z hz 0 0).mul_const (v 0)).add ((hX' z hz 0 1).mul_const (v 1))
    convert h1 using 1
    · funext t; simp only [x0', Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp only [x0'', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx1'_d : ∀ z ∈ Icc z_o z_i, HasDerivAt x1' (x1'' z) z := fun z hz => by
    have h1 := ((hX' z hz 1 0).mul_const (v 0)).add ((hX' z hz 1 1).mul_const (v 1))
    convert h1 using 1
    · funext t; simp only [x1', Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp only [x1'', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx0'_cont : ContinuousOn x0' (Icc z_o z_i) := by
    have heq : x0' = fun z => X' z 0 0 * v 0 + X' z 0 1 * v 1 := by
      funext z; simp only [x0', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq]; exact ((hX'_cont 0 0).mul continuousOn_const).add ((hX'_cont 0 1).mul continuousOn_const)
  have hx1'_cont : ContinuousOn x1' (Icc z_o z_i) := by
    have heq : x1' = fun z => X' z 1 0 * v 0 + X' z 1 1 * v 1 := by
      funext z; simp only [x1', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq]; exact ((hX'_cont 1 0).mul continuousOn_const).add ((hX'_cont 1 1).mul continuousOn_const)
  have hode_v0 : ∀ z ∈ Icc z_o z_i,
      p0 * x0'' z + q * B z * (-x1' z) + (1 / 2 : ℝ) * q * B' z * (-x1 z) +
      q * (g1 z * x0 z - g2 z * x1 z) = 0 := fun z hz => (matrix_ode_to_vec_ode (hode z hz) v).1
  have hode_v1 : ∀ z ∈ Icc z_o z_i,
      p0 * x1'' z + q * B z * x0' z + (1 / 2 : ℝ) * q * B' z * x0 z +
      q * (-g2 z * x0 z - g1 z * x1 z) = 0 := fun z hz => (matrix_ode_to_vec_ode (hode z hz) v).2
  have hx0_zo : x0 z_o = 0 := by simp [x0, hXzo]
  have hx1_zo : x1 z_o = 0 := by simp [x1, hXzo]
  have hx0_zi : x0 z_i = 0 := by simp [x0, hXzi]
  have hx1_zi : x1 z_i = 0 := by simp [x1, hXzi]
  have hx'_zo : x0' z_o ^ 2 + x1' z_o ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    simp [x0', x1', hX'zo]
  -- Step 1: Prove π / s ≤ z_i - z_o by radial Sturm comparison!
  have hpi_le : Real.pi / s ≤ z_i - z_o := by
    by_contra hlt
    push Not at hlt
    have hs_lt : s * (z_i - z_o) < Real.pi := (lt_div_iff₀' hs_pos).mp hlt
    have hst := lab_ray_radial_sturm hzi hp0 hΛ hs_lt hx0_d hx1_d hx0'_d hx1'_d
      hx0'_cont hx1'_cont hode_v0 hode_v1 hΛ_bound hx0_zo hx1_zo (by rw [hx'_zo]; exact hw_pos)
    have hpos_zi := (hst.1 z_i ⟨hzi, le_rfl⟩).2
    simp [hx0_zi, hx1_zi] at hpos_zi
  set z_f := z_o + Real.pi / (2 * s)
  set z_b := z_i - Real.pi / (2 * s)
  have hzf_gt : z_o < z_f := by linarith [div_pos Real.pi_pos (mul_pos two_pos hs_pos)]
  have hzb_lt : z_b < z_i := by linarith [div_pos Real.pi_pos (mul_pos two_pos hs_pos)]
  have hdisj : z_f ≤ z_b := by
    have : Real.pi / (2 * s) + Real.pi / (2 * s) = Real.pi / s := by field_simp [hs_pos.ne']; ring
    linarith
  -- Step 2: Forward quarter-period bound on [z_o, z_f]
  have hsub_f : Icc z_o z_f ⊆ Icc z_o z_i := Icc_subset_Icc_right (le_trans hdisj hzb_lt.le)
  have hfwd_bound : (v 0 ^ 2 + v 1 ^ 2) * (Real.pi / (4 * s)) ≤
      ∫ z in z_o..z_f, (x0' z ^ 2 + x1' z ^ 2) := by
    have hs_eq : s * (z_f - z_o) = Real.pi / 2 := by
      simp only [z_f]; field_simp [hs_pos.ne']; ring
    have hst := lab_ray_radial_sturm hzf_gt hp0 hΛ (by rw [hs_eq]; linarith [Real.pi_pos])
      (fun z hz => hx0_d z (hsub_f hz)) (fun z hz => hx1_d z (hsub_f hz))
      (fun z hz => hx0'_d z (hsub_f hz)) (fun z hz => hx1'_d z (hsub_f hz))
      (hx0'_cont.mono hsub_f) (hx1'_cont.mono hsub_f)
      (fun z hz => hode_v0 z (hsub_f hz)) (fun z hz => hode_v1 z (hsub_f hz))
      (fun z hz => hΛ_bound z (hsub_f hz)) hx0_zo hx1_zo (by rw [hx'_zo]; exact hw_pos)
    have h2 := hst.2 (by linarith)
    rw [Real.sq_sqrt (by rw [hx'_zo]; exact hw_pos.le), hx'_zo,
        integral_cos_sq_quarter_period hs_pos] at h2
    exact h2
  -- Step 3: Backward quarter-period bound on [z_b, z_i] via time-reversal y(t) = x(z_i - t)
  have hbwd_bound : (x0' z_i ^ 2 + x1' z_i ^ 2) * (Real.pi / (4 * s)) ≤
      ∫ z in z_b..z_i, (x0' z ^ 2 + x1' z ^ 2) := by
    by_cases hzi0 : x0' z_i ^ 2 + x1' z_i ^ 2 = 0
    · rw [hzi0, zero_mul]
      exact intervalIntegral.integral_nonneg hzb_lt.le fun _ _ => by positivity
    have hwi_pos : 0 < x0' z_i ^ 2 + x1' z_i ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hzi0)
    set L := Real.pi / (2 * s)
    have hL_pos : 0 < L := div_pos Real.pi_pos (mul_pos two_pos hs_pos)
    have hmap : ∀ t ∈ Icc 0 L, z_i - t ∈ Icc z_o z_i := fun t ht =>
      ⟨by linarith [ht.2, hzf_gt, hdisj], by linarith [ht.1]⟩
    set y0 := fun t => x0 (z_i - t)
    set y1 := fun t => x1 (z_i - t)
    set y0' := fun t => -x0' (z_i - t)
    set y1' := fun t => -x1' (z_i - t)
    set y0'' := fun t => x0'' (z_i - t)
    set y1'' := fun t => x1'' (z_i - t)
    have hsub_d : ∀ t : ℝ, HasDerivAt (fun τ : ℝ => z_i - τ) (-1) t := fun t => by
      simpa using (hasDerivAt_id t).const_sub z_i
    have hy0_d : ∀ t ∈ Icc 0 L, HasDerivAt y0 (y0' t) t := fun t ht => by
      have h1 := (hx0_d (z_i - t) (hmap t ht)).comp t (hsub_d t)
      have hv : x0' (z_i - t) * -1 = y0' t := by simp only [y0']; ring
      rwa [hv] at h1
    have hy1_d : ∀ t ∈ Icc 0 L, HasDerivAt y1 (y1' t) t := fun t ht => by
      have h1 := (hx1_d (z_i - t) (hmap t ht)).comp t (hsub_d t)
      have hv : x1' (z_i - t) * -1 = y1' t := by simp only [y1']; ring
      rwa [hv] at h1
    have hy0'_d : ∀ t ∈ Icc 0 L, HasDerivAt y0' (y0'' t) t := fun t ht => by
      have h1 := ((hx0'_d (z_i - t) (hmap t ht)).comp t (hsub_d t)).neg
      have hv : -(x0'' (z_i - t) * -1) = y0'' t := by simp only [y0'']; ring
      rwa [hv] at h1
    have hy1'_d : ∀ t ∈ Icc 0 L, HasDerivAt y1' (y1'' t) t := fun t ht => by
      have h1 := ((hx1'_d (z_i - t) (hmap t ht)).comp t (hsub_d t)).neg
      have hv : -(x1'' (z_i - t) * -1) = y1'' t := by simp only [y1'']; ring
      rwa [hv] at h1
    have hmap_cont : ContinuousOn (fun t : ℝ => z_i - t) (Icc 0 L) :=
      (by fun_prop : Continuous fun t : ℝ => z_i - t).continuousOn
    have hy0'_cont : ContinuousOn y0' (Icc 0 L) := (hx0'_cont.comp hmap_cont hmap).neg
    have hy1'_cont : ContinuousOn y1' (Icc 0 L) := (hx1'_cont.comp hmap_cont hmap).neg
    have hs_eq : s * (L - 0) = Real.pi / 2 := by
      simp only [L]; field_simp [hs_pos.ne']; ring
    have hst := lab_ray_radial_sturm hL_pos hp0 hΛ (q := q) (by rw [hs_eq]; linarith [Real.pi_pos])
      (B := fun t => -B (z_i - t)) (B' := fun t => B' (z_i - t))
      (g1 := fun t => g1 (z_i - t)) (g2 := fun t => g2 (z_i - t))
      hy0_d hy1_d hy0'_d hy1'_d hy0'_cont hy1'_cont
      (fun t ht => by
        simp only [y0, y1, y0', y1', y0'']
        linear_combination hode_v0 (z_i - t) (hmap t ht))
      (fun t ht => by
        simp only [y0, y1, y0', y1', y1'']
        linear_combination hode_v1 (z_i - t) (hmap t ht))
      (fun t ht => by
        have hb := hΛ_bound (z_i - t) (hmap t ht)
        have hneg : (q * -B (z_i - t) / (2 * p0)) ^ 2 = (q * B (z_i - t) / (2 * p0)) ^ 2 := by ring
        rwa [hneg])
      (by simp [y0, hx0_zi]) (by simp [y1, hx1_zi])
      (by simp [y0', y1']; exact hwi_pos)
    have h2 := hst.2 (by linarith)
    have hy_sq0 : y0' 0 ^ 2 + y1' 0 ^ 2 = x0' z_i ^ 2 + x1' z_i ^ 2 := by simp [y0', y1']
    rw [Real.sq_sqrt (by rw [hy_sq0]; exact hwi_pos.le), hy_sq0] at h2
    have hcos : ∫ t in (0 : ℝ)..L, (Real.cos (s * (t - 0))) ^ 2 = Real.pi / (4 * s) := by
      have := integral_cos_sq_quarter_period (a := (0 : ℝ)) hs_pos
      simpa [L] using this
    rw [hcos] at h2
    have hsub_int : ∫ t in (0 : ℝ)..L, (y0' t ^ 2 + y1' t ^ 2) =
        ∫ z in z_b..z_i, (x0' z ^ 2 + x1' z ^ 2) := by
      have heq : (fun t => y0' t ^ 2 + y1' t ^ 2) = fun t => x0' (z_i - t) ^ 2 + x1' (z_i - t) ^ 2 := by
        funext t; simp only [y0', y1']; ring
      rw [heq]
      have := intervalIntegral.integral_comp_sub_left (fun z => x0' z ^ 2 + x1' z ^ 2) z_i
        (a := (0 : ℝ)) (b := L)
      simpa [z_b, L] using this
    linarith
  -- Step 4: Combine forward and backward integrals
  have hf_cont : ContinuousOn (fun z => x0' z ^ 2 + x1' z ^ 2) (Icc z_o z_i) :=
    (hx0'_cont.pow 2).add (hx1'_cont.pow 2)
  have i1 : IntervalIntegrable (fun z => x0' z ^ 2 + x1' z ^ 2) volume z_o z_f :=
    (hf_cont.mono hsub_f).intervalIntegrable_of_Icc hzf_gt.le
  have i2 : IntervalIntegrable (fun z => x0' z ^ 2 + x1' z ^ 2) volume z_f z_b :=
    (hf_cont.mono (Icc_subset_Icc hzf_gt.le hzb_lt.le)).intervalIntegrable_of_Icc hdisj
  have i3 : IntervalIntegrable (fun z => x0' z ^ 2 + x1' z ^ 2) volume z_b z_i :=
    (hf_cont.mono (Icc_subset_Icc_left (le_trans hzf_gt.le hdisj))).intervalIntegrable_of_Icc hzb_lt.le
  have hmid : 0 ≤ ∫ z in z_f..z_b, (x0' z ^ 2 + x1' z ^ 2) :=
    intervalIntegral.integral_nonneg hdisj fun _ _ => by positivity
  have hsplit : (∫ z in z_o..z_f, (x0' z ^ 2 + x1' z ^ 2)) +
      (∫ z in z_b..z_i, (x0' z ^ 2 + x1' z ^ 2)) ≤
      ∫ z in z_o..z_i, (x0' z ^ 2 + x1' z ^ 2) := by
    have ha1 := intervalIntegral.integral_add_adjacent_intervals i1 i2
    have ha2 := intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3
    linarith
  have hrhs : dotProduct v (((Real.pi / (8 * s)) •
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (X' z_i)ᵀ * X' z_i)) *ᵥ v) =
      (1 / 2 : ℝ) * ((v 0 ^ 2 + v 1 ^ 2) * (Real.pi / (4 * s)) +
        (x0' z_i ^ 2 + x1' z_i ^ 2) * (Real.pi / (4 * s))) := by
    simp only [x0', x1', dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_two, smul_eq_mul]
    norm_num; ring
  rw [hrhs]
  linarith

/-- Theorem 4.1(ii), unshielded low-field working-distance Loewner floor:
with residual field bound `Λ_wd` on disjoint drifts `[z_o, z_o + d_o]` and `[z_i - d_i, z_i]`
satisfying `√Λ_wd · max(d_o, d_i) ≤ π / 2`,
`C_c ⪰ (d_o / 2)(1 - Λ_wd d_o² / 3) I₂ + (d_i / 2)(1 - Λ_wd d_i² / 3) M⁻¹ M⁻ᵀ`. -/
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
       (d_i / 2 * (1 - (1 / 3 : ℝ) * Λwd * d_i ^ 2)) • ((X' z_i)ᵀ * X' z_i)) := by
  have hzi : z_o ≤ z_i := by linarith
  unfold LoewnerGE
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hsymm : (CcMagMatrix X' z_o z_i -
      ((d_o / 2 * (1 - (1 / 3 : ℝ) * Λwd * d_o ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
       (d_i / 2 * (1 - (1 / 3 : ℝ) * Λwd * d_i ^ 2)) • ((X' z_i)ᵀ * X' z_i))).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [CcMagMatrix, matIntegral, Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have h1 : (∫ z in z_o..z_i, ((X' z)ᵀ * X' z) j i) = ∫ z in z_o..z_i, ((X' z)ᵀ * X' z) i j :=
      intervalIntegral.integral_congr fun z _ => by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]; ring
    have h2 : (1 : Matrix (Fin 2) (Fin 2) ℝ) j i = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
      fin_cases i <;> fin_cases j <;> simp
    have h3 : ((X' z_i)ᵀ * X' z_i) j i = ((X' z_i)ᵀ * X' z_i) i j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]; ring
    rw [h1, h2, h3]
  refine ⟨hsymm, fun v => ?_⟩
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
  rw [dotProduct_CcMag_mulVec hzi hX'_cont v]
  set x0 := fun z => (X z *ᵥ v) 0
  set x1 := fun z => (X z *ᵥ v) 1
  set x0' := fun z => (X' z *ᵥ v) 0
  set x1' := fun z => (X' z *ᵥ v) 1
  set x0'' := fun z => (X'' z *ᵥ v) 0
  set x1'' := fun z => (X'' z *ᵥ v) 1
  have hx0_d : ∀ z ∈ Icc z_o z_i, HasDerivAt x0 (x0' z) z := fun z hz => by
    have h1 := ((hX z hz 0 0).mul_const (v 0)).add ((hX z hz 0 1).mul_const (v 1))
    convert h1 using 1
    · funext t; simp only [x0, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp only [x0', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx1_d : ∀ z ∈ Icc z_o z_i, HasDerivAt x1 (x1' z) z := fun z hz => by
    have h1 := ((hX z hz 1 0).mul_const (v 0)).add ((hX z hz 1 1).mul_const (v 1))
    convert h1 using 1
    · funext t; simp only [x1, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp only [x1', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx0'_d : ∀ z ∈ Icc z_o z_i, HasDerivAt x0' (x0'' z) z := fun z hz => by
    have h1 := ((hX' z hz 0 0).mul_const (v 0)).add ((hX' z hz 0 1).mul_const (v 1))
    convert h1 using 1
    · funext t; simp only [x0', Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp only [x0'', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx1'_d : ∀ z ∈ Icc z_o z_i, HasDerivAt x1' (x1'' z) z := fun z hz => by
    have h1 := ((hX' z hz 1 0).mul_const (v 0)).add ((hX' z hz 1 1).mul_const (v 1))
    convert h1 using 1
    · funext t; simp only [x1', Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp only [x1'', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx0'_cont : ContinuousOn x0' (Icc z_o z_i) := by
    have heq : x0' = fun z => X' z 0 0 * v 0 + X' z 0 1 * v 1 := by
      funext z; simp only [x0', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq]; exact ((hX'_cont 0 0).mul continuousOn_const).add ((hX'_cont 0 1).mul continuousOn_const)
  have hx1'_cont : ContinuousOn x1' (Icc z_o z_i) := by
    have heq : x1' = fun z => X' z 1 0 * v 0 + X' z 1 1 * v 1 := by
      funext z; simp only [x1', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq]; exact ((hX'_cont 1 0).mul continuousOn_const).add ((hX'_cont 1 1).mul continuousOn_const)
  have hode_v0 : ∀ z ∈ Icc z_o z_i,
      p0 * x0'' z + q * B z * (-x1' z) + (1 / 2 : ℝ) * q * B' z * (-x1 z) +
      q * (g1 z * x0 z - g2 z * x1 z) = 0 := fun z hz => (matrix_ode_to_vec_ode (hode z hz) v).1
  have hode_v1 : ∀ z ∈ Icc z_o z_i,
      p0 * x1'' z + q * B z * x0' z + (1 / 2 : ℝ) * q * B' z * x0 z +
      q * (-g2 z * x0 z - g1 z * x1 z) = 0 := fun z hz => (matrix_ode_to_vec_ode (hode z hz) v).2
  have hx0_zo : x0 z_o = 0 := by simp [x0, hXzo]
  have hx1_zo : x1 z_o = 0 := by simp [x1, hXzo]
  have hx0_zi : x0 z_i = 0 := by simp [x0, hXzi]
  have hx1_zi : x1 z_i = 0 := by simp [x1, hXzi]
  have hx'_zo : x0' z_o ^ 2 + x1' z_o ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by simp [x0', x1', hX'zo]
  -- Left drift bound on [z_o, z_o + d_o]
  have hleft_bound : (v 0 ^ 2 + v 1 ^ 2) * (d_o * (1 - (1 / 3 : ℝ) * Λwd * d_o ^ 2)) ≤
      ∫ z in z_o..(z_o + d_o), (x0' z ^ 2 + x1' z ^ 2) := by
    by_cases hdo0 : d_o = 0
    · simp [hdo0]
    by_cases hv0 : v 0 ^ 2 + v 1 ^ 2 = 0
    · rw [hv0, zero_mul]
      exact intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity
    have hdo_pos : 0 < d_o := lt_of_le_of_ne hdo (Ne.symm hdo0)
    have hw_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hv0)
    have hsub_l : Icc z_o (z_o + d_o) ⊆ Icc z_o z_i := Icc_subset_Icc_right (by linarith)
    have hst := lab_ray_radial_sturm (by linarith : z_o < z_o + d_o) hp0 hΛwd
      (by simp only [add_sub_cancel_left]; linarith [Real.pi_pos])
      (fun z hz => hx0_d z (hsub_l hz)) (fun z hz => hx1_d z (hsub_l hz))
      (fun z hz => hx0'_d z (hsub_l hz)) (fun z hz => hx1'_d z (hsub_l hz))
      (hx0'_cont.mono hsub_l) (hx1'_cont.mono hsub_l)
      (fun z hz => hode_v0 z (hsub_l hz)) (fun z hz => hode_v1 z (hsub_l hz))
      hwd_left hx0_zo hx1_zo (by rw [hx'_zo]; exact hw_pos)
    have h2 := hst.2 (by simp only [add_sub_cancel_left]; exact hdo_le)
    rw [Real.sq_sqrt (by rw [hx'_zo]; exact hw_pos.le), hx'_zo] at h2
    exact le_trans (mul_le_mul_of_nonneg_left (integral_cos_sq_wd_lower hdo hΛwd) hw_pos.le) h2
  -- Right drift bound on [z_i - d_i, z_i]
  have hright_bound : (x0' z_i ^ 2 + x1' z_i ^ 2) * (d_i * (1 - (1 / 3 : ℝ) * Λwd * d_i ^ 2)) ≤
      ∫ z in (z_i - d_i)..z_i, (x0' z ^ 2 + x1' z ^ 2) := by
    by_cases hdi0 : d_i = 0
    · simp [hdi0]
    by_cases hwi0 : x0' z_i ^ 2 + x1' z_i ^ 2 = 0
    · rw [hwi0, zero_mul]
      exact intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity
    have hdi_pos : 0 < d_i := lt_of_le_of_ne hdi (Ne.symm hdi0)
    have hwi_pos : 0 < x0' z_i ^ 2 + x1' z_i ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hwi0)
    have hmap : ∀ t ∈ Icc 0 d_i, z_i - t ∈ Icc z_o z_i := fun t ht =>
      ⟨by linarith [ht.2, hdo, hsum], by linarith [ht.1]⟩
    have hmap_r : ∀ t ∈ Icc 0 d_i, z_i - t ∈ Icc (z_i - d_i) z_i := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    set y0 := fun t => x0 (z_i - t)
    set y1 := fun t => x1 (z_i - t)
    set y0' := fun t => -x0' (z_i - t)
    set y1' := fun t => -x1' (z_i - t)
    set y0'' := fun t => x0'' (z_i - t)
    set y1'' := fun t => x1'' (z_i - t)
    have hsub_d : ∀ t : ℝ, HasDerivAt (fun τ : ℝ => z_i - τ) (-1) t := fun t => by
      simpa using (hasDerivAt_id t).const_sub z_i
    have hy0_d : ∀ t ∈ Icc 0 d_i, HasDerivAt y0 (y0' t) t := fun t ht => by
      have h1 := (hx0_d (z_i - t) (hmap t ht)).comp t (hsub_d t)
      have hv : x0' (z_i - t) * -1 = y0' t := by simp only [y0']; ring
      rwa [hv] at h1
    have hy1_d : ∀ t ∈ Icc 0 d_i, HasDerivAt y1 (y1' t) t := fun t ht => by
      have h1 := (hx1_d (z_i - t) (hmap t ht)).comp t (hsub_d t)
      have hv : x1' (z_i - t) * -1 = y1' t := by simp only [y1']; ring
      rwa [hv] at h1
    have hy0'_d : ∀ t ∈ Icc 0 d_i, HasDerivAt y0' (y0'' t) t := fun t ht => by
      have h1 := ((hx0'_d (z_i - t) (hmap t ht)).comp t (hsub_d t)).neg
      have hv : -(x0'' (z_i - t) * -1) = y0'' t := by simp only [y0'']; ring
      rwa [hv] at h1
    have hy1'_d : ∀ t ∈ Icc 0 d_i, HasDerivAt y1' (y1'' t) t := fun t ht => by
      have h1 := ((hx1'_d (z_i - t) (hmap t ht)).comp t (hsub_d t)).neg
      have hv : -(x1'' (z_i - t) * -1) = y1'' t := by simp only [y1'']; ring
      rwa [hv] at h1
    have hmap_cont : ContinuousOn (fun t : ℝ => z_i - t) (Icc 0 d_i) :=
      (by fun_prop : Continuous fun t : ℝ => z_i - t).continuousOn
    have hy0'_cont : ContinuousOn y0' (Icc 0 d_i) := (hx0'_cont.comp hmap_cont hmap).neg
    have hy1'_cont : ContinuousOn y1' (Icc 0 d_i) := (hx1'_cont.comp hmap_cont hmap).neg
    have hst := lab_ray_radial_sturm hdi_pos hp0 hΛwd (q := q)
      (by simp only [sub_zero]; linarith [Real.pi_pos])
      (B := fun t => -B (z_i - t)) (B' := fun t => B' (z_i - t))
      (g1 := fun t => g1 (z_i - t)) (g2 := fun t => g2 (z_i - t))
      hy0_d hy1_d hy0'_d hy1'_d hy0'_cont hy1'_cont
      (fun t ht => by
        simp only [y0, y1, y0', y1', y0'']
        linear_combination hode_v0 (z_i - t) (hmap t ht))
      (fun t ht => by
        simp only [y0, y1, y0', y1', y1'']
        linear_combination hode_v1 (z_i - t) (hmap t ht))
      (fun t ht => by
        have hb := hwd_right (z_i - t) (hmap_r t ht)
        have hneg : (q * -B (z_i - t) / (2 * p0)) ^ 2 = (q * B (z_i - t) / (2 * p0)) ^ 2 := by ring
        rwa [hneg])
      (by simp [y0, hx0_zi]) (by simp [y1, hx1_zi])
      (by simp [y0', y1']; exact hwi_pos)
    have h2 := hst.2 (by simp only [sub_zero]; exact hdi_le)
    have hy_sq0 : y0' 0 ^ 2 + y1' 0 ^ 2 = x0' z_i ^ 2 + x1' z_i ^ 2 := by simp [y0', y1']
    rw [Real.sq_sqrt (by rw [hy_sq0]; exact hwi_pos.le), hy_sq0] at h2
    have hcos_ge : d_i * (1 - (1 / 3 : ℝ) * Λwd * d_i ^ 2) ≤
        ∫ t in (0 : ℝ)..d_i, (Real.cos (Real.sqrt Λwd * (t - 0))) ^ 2 := by
      simpa using integral_cos_sq_wd_lower (a := (0 : ℝ)) hdi hΛwd
    have hsub_int : ∫ t in (0 : ℝ)..d_i, (y0' t ^ 2 + y1' t ^ 2) =
        ∫ z in (z_i - d_i)..z_i, (x0' z ^ 2 + x1' z ^ 2) := by
      have heq : (fun t => y0' t ^ 2 + y1' t ^ 2) = fun t => x0' (z_i - t) ^ 2 + x1' (z_i - t) ^ 2 := by
        funext t; simp only [y0', y1']; ring
      rw [heq]
      have := intervalIntegral.integral_comp_sub_left (fun z => x0' z ^ 2 + x1' z ^ 2) z_i
        (a := (0 : ℝ)) (b := d_i)
      simpa using this
    have h3 := le_trans (mul_le_mul_of_nonneg_left hcos_ge hwi_pos.le) h2
    linarith
  -- Combine left and right drift bounds
  have hf_cont : ContinuousOn (fun z => x0' z ^ 2 + x1' z ^ 2) (Icc z_o z_i) :=
    (hx0'_cont.pow 2).add (hx1'_cont.pow 2)
  have h1 : z_o ≤ z_o + d_o := by linarith
  have h2 : z_o + d_o ≤ z_i - d_i := by linarith
  have h3 : z_i - d_i ≤ z_i := by linarith
  have i1 : IntervalIntegrable (fun z => x0' z ^ 2 + x1' z ^ 2) volume z_o (z_o + d_o) :=
    (hf_cont.mono (Icc_subset_Icc_right (le_trans h2 h3))).intervalIntegrable_of_Icc h1
  have i2 : IntervalIntegrable (fun z => x0' z ^ 2 + x1' z ^ 2) volume (z_o + d_o) (z_i - d_i) :=
    (hf_cont.mono (Icc_subset_Icc h1 h3)).intervalIntegrable_of_Icc h2
  have i3 : IntervalIntegrable (fun z => x0' z ^ 2 + x1' z ^ 2) volume (z_i - d_i) z_i :=
    (hf_cont.mono (Icc_subset_Icc_left (le_trans h1 h2))).intervalIntegrable_of_Icc h3
  have hmid : 0 ≤ ∫ z in (z_o + d_o)..(z_i - d_i), (x0' z ^ 2 + x1' z ^ 2) :=
    intervalIntegral.integral_nonneg h2 fun _ _ => by positivity
  have hsplit : (∫ z in z_o..(z_o + d_o), (x0' z ^ 2 + x1' z ^ 2)) +
      (∫ z in (z_i - d_i)..z_i, (x0' z ^ 2 + x1' z ^ 2)) ≤
      ∫ z in z_o..z_i, (x0' z ^ 2 + x1' z ^ 2) := by
    have ha1 := intervalIntegral.integral_add_adjacent_intervals i1 i2
    have ha2 := intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3
    linarith
  have hrhs : dotProduct v
      (((d_o / 2 * (1 - (1 / 3 : ℝ) * Λwd * d_o ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (d_i / 2 * (1 - (1 / 3 : ℝ) * Λwd * d_i ^ 2)) • ((X' z_i)ᵀ * X' z_i)) *ᵥ v) =
      (1 / 2 : ℝ) * ((v 0 ^ 2 + v 1 ^ 2) * (d_o * (1 - (1 / 3 : ℝ) * Λwd * d_o ^ 2)) +
        (x0' z_i ^ 2 + x1' z_i ^ 2) * (d_i * (1 - (1 / 3 : ℝ) * Λwd * d_i ^ 2))) := by
    simp only [x0', x1', dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_two, smul_eq_mul]
    norm_num; ring
  rw [hrhs]
  linarith

/-- Theorem 4.1(iii), strictness for 2D stigmatic columns:
with `κ_max > 0`, `R > 0`, a pure quadrupole (`B ≡ 0`) satisfies
`λ_max(Q_Lar) ≤ 2 κ_max / R < κ_max² + 2 κ_max / R = Λ_max`, and for a constant saturated
pure quadrupole the orthogonal eigendirection satisfies `h_⊥(z) = Λ^{-1/2} sinh(√Λ (z - z_o)) > 0`
for all `z > z_o`, preventing a stigmatic image `X(z_i) = 0`. -/
theorem law2_strict_2d_stigmatic_obstruction
    {kmax R z_o z_i : ℝ} (hkmax : 0 < kmax) (hR : 0 < R) (hzi : z_o < z_i) :
    (2 * kmax / R < lambdaMax kmax R) ∧
    (0 < (1 / Real.sqrt (2 * kmax / R)) *
      Real.sinh (Real.sqrt (2 * kmax / R) * (z_i - z_o))) := by
  constructor
  · unfold lambdaMax
    nlinarith
  · have hpos : 0 < 2 * kmax / R := by positivity
    have hs : 0 < Real.sqrt (2 * kmax / R) := Real.sqrt_pos.mpr hpos
    have harg : 0 < Real.sqrt (2 * kmax / R) * (z_i - z_o) := mul_pos hs (sub_pos.mpr hzi)
    have hsinh : 0 < Real.sinh (Real.sqrt (2 * kmax / R) * (z_i - z_o)) := by
      rw [Real.sinh_eq]
      have hexp : Real.exp (-(Real.sqrt (2 * kmax / R) * (z_i - z_o))) <
          Real.exp (Real.sqrt (2 * kmax / R) * (z_i - z_o)) :=
        Real.exp_lt_exp.mpr (by linarith)
      linarith
    exact mul_pos (one_div_pos.mpr hs) hsinh

/-- Theorem 4.1(iii), exact pure round-lens recovery:
when `G ≡ 0` and `X_lab(z) = h(z) R(θ_L(z))ᵀ` with `θ_L' = κ`,
`(X'_lab)ᵀ X'_lab = ((h')² + κ² h²) I₂`, doubling the Dirichlet integrand and recovering
Theorem 3.1's `CcRound • I₂`. -/
theorem law2_round_lens_recovery
    {z_o z_i : ℝ} (hzi : z_o < z_i)
    {h h' h'' κ θL : ℝ → ℝ}
    (hh : ∀ z ∈ Icc z_o z_i, HasDerivAt h (h' z) z)
    (hh' : ∀ z ∈ Icc z_o z_i, HasDerivAt h' (h'' z) z)
    (_hθ : ∀ z ∈ Icc z_o z_i, HasDerivAt θL (κ z) z)
    (hode : ∀ z ∈ Icc z_o z_i, h'' z + (κ z) ^ 2 * h z = 0)
    (hκ_cont : ContinuousOn κ (Icc z_o z_i))
    (hh'_cont : ContinuousOn h' (Icc z_o z_i))
    (hzo : h z_o = 0) (hzi0 : h z_i = 0) :
    let X' := fun z => h' z • (rotMat (θL z))ᵀ + (h z * κ z) • ((rotMat (θL z))ᵀ * JMat)
    CcMagMatrix X' z_o z_i = CcRound κ h z_o z_i • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  dsimp only
  have hh_cont : ContinuousOn h (Icc z_o z_i) := fun z hz => (hh z hz).continuousAt.continuousWithinAt
  have hCc_eq := law1_Cc_eq_integral_h'_sq hzi hh hh' hode hκ_cont hh'_cont hzo hzi0
  have hmat_id : ∀ z : ℝ,
      ((h' z • (rotMat (θL z))ᵀ + (h z * κ z) • ((rotMat (θL z))ᵀ * JMat))ᵀ *
        (h' z • (rotMat (θL z))ᵀ + (h z * κ z) • ((rotMat (θL z))ᵀ * JMat))) =
      ((h' z) ^ 2 + (κ z) ^ 2 * (h z) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro z
    ext i j
    have hsc := Real.sin_sq_add_cos_sq (θL z)
    fin_cases i <;> fin_cases j <;>
    · simp only [rotMat, JMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul]
      norm_num
      nlinarith [hsc]
  ext i j
  simp only [CcMagMatrix, matIntegral, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  have hcongr : ∫ z in z_o..z_i,
      ((h' z • (rotMat (θL z))ᵀ + (h z * κ z) • ((rotMat (θL z))ᵀ * JMat))ᵀ *
        (h' z • (rotMat (θL z))ᵀ + (h z * κ z) • ((rotMat (θL z))ᵀ * JMat))) i j =
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j) *
        ∫ z in z_o..z_i, ((h' z) ^ 2 + (κ z) ^ 2 * (h z) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z _ => ?_
    rw [hmat_id z]
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hcongr]
  have i1 : IntervalIntegrable (fun z => (h' z) ^ 2) volume z_o z_i :=
    (hh'_cont.pow 2).intervalIntegrable_of_Icc hzi.le
  have i2 : IntervalIntegrable (fun z => (κ z) ^ 2 * (h z) ^ 2) volume z_o z_i :=
    ((hκ_cont.pow 2).mul (hh_cont.pow 2)).intervalIntegrable_of_Icc hzi.le
  rw [intervalIntegral.integral_add i1 i2, ← hCc_eq]
  have hCc_def : ∫ z in z_o..z_i, (κ z) ^ 2 * (h z) ^ 2 = CcRound κ h z_o z_i := rfl
  rw [hCc_def]
  ring

end ChargedParticleOptics
