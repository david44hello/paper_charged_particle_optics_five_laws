-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ChargedParticleOptics.Defs

/-!
# Concrete Non-Vacuous Witnesses for Charged-Particle Optics Definitions

Compiles concrete, non-degenerate instances satisfying every definition and hypothesis
structure in `ChargedParticleOptics.Defs`, verifying non-vacuity and agreement with
standard mathematical objects (uniform solenoid round lens hitting `C_c = π / (2 κ_max)`,
symmetric traceless quadrupole, orthogonal Larmor rotation, non-trivial Loewner order,
and constant-strength hexapole hitting `Q[k₃] = L_h³ / 3`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Matrix

namespace ChargedParticleOptics

/-- Concrete witness: uniform solenoid with `κ(z) = 1` on `[0, π]`, axial ray `h(z) = sin z`. -/
theorem witness_uniform_solenoid_ray :
    Real.sin 0 = 0 ∧ Real.cos 0 = 1 ∧ Real.sin Real.pi = 0 ∧ |Real.cos Real.pi| = 1 ∧
    (∀ z : ℝ, HasDerivAt Real.sin (Real.cos z) z) ∧
    (∀ z : ℝ, HasDerivAt Real.cos (-((1 : ℝ) ^ 2 * Real.sin z)) z) := by
  refine ⟨Real.sin_zero, Real.cos_zero, Real.sin_pi, ?_, ?_, ?_⟩
  · simp [Real.cos_pi]
  · intro z; exact Real.hasDerivAt_sin z
  · intro z
    have h := Real.hasDerivAt_cos z
    simpa using h

/-- Concrete witness: `CcRound` for the uniform solenoid `κ ≡ 1`, `h(z) = sin z` on `[0, π]`
equals `π / 2 > 0`, hitting Theorem 3.1(iii)'s universal floor `(π / 4) (1 + 1²) = π / 2`. -/
theorem witness_uniform_solenoid_Cc :
    CcRound (fun _ => (1 : ℝ)) Real.sin 0 Real.pi = Real.pi / 2 := by
  unfold CcRound
  have h1 : ∀ z : ℝ, (1 : ℝ) ^ 2 * Real.sin z ^ 2 = Real.sin z ^ 2 := fun z => by ring
  simp_rw [h1]
  have hF : ∀ z ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t => t / 2 - Real.sin (2 * t) / 4) (Real.sin z ^ 2) z := by
    intro z _
    have h2t : HasDerivAt (fun t : ℝ => 2 * t) 2 z := by
      simpa using (hasDerivAt_id z).const_mul (2 : ℝ)
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (2 * t)) (Real.cos (2 * z) * 2) z :=
      (Real.hasDerivAt_sin (2 * z)).comp z h2t
    have hsub : HasDerivAt (fun t : ℝ => t / 2 - Real.sin (2 * t) / 4)
        (1 / 2 - Real.cos (2 * z) * 2 / 4) z :=
      ((hasDerivAt_id z).div_const (2 : ℝ)).sub (hsin.div_const (4 : ℝ))
    have hval : 1 / 2 - Real.cos (2 * z) * 2 / 4 = Real.sin z ^ 2 := by
      have hcos := Real.cos_two_mul z
      have hsc := Real.sin_sq_add_cos_sq z
      linarith
    rwa [hval] at hsub
  have hint : IntervalIntegrable (fun z => Real.sin z ^ 2) volume 0 Real.pi :=
    (Real.continuous_sin.pow 2).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp [Real.sin_two_mul, Real.sin_pi, Real.sin_zero]

/-- Concrete witness: symmetric traceless quadrupole `quadMat 3 4` has `quadrupoleStrength 3 4 = 5`
and is non-zero, symmetric, and traceless. -/
theorem witness_quadrupole :
    (quadMat 3 4)ᵀ = quadMat 3 4 ∧
    Matrix.trace (quadMat 3 4) = 0 ∧
    quadrupoleStrength 3 4 = 5 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [quadMat]
  · simp [quadMat, Matrix.trace, Fin.sum_univ_two]
  · unfold quadrupoleStrength
    have h25 : (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 := by norm_num
    rw [h25, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]

/-- Concrete witness: Larmor rotation matrix `rotMat θ` is orthogonal (`R(θ)ᵀ * R(θ) = 1`). -/
theorem witness_rotMat_orth (θ : ℝ) : (rotMat θ)ᵀ * rotMat θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Concrete witness: Loewner order `LoewnerGE` is non-vacuous and strict on `2 × 2` matrices
(`2 • 1 ⪰ 1` holds and `1 ⪰ 2 • 1` fails). -/
theorem witness_loewner_nontrivial :
    LoewnerGE ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 ∧
    ¬ LoewnerGE (1 : Matrix (Fin 2) (Fin 2) ℝ) ((2 : ℝ) • 1) := by
  constructor
  · unfold LoewnerGE
    have hsub : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num
    rw [hsub]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one, fun v => ?_⟩
    simp [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two]
    nlinarith
  · unfold LoewnerGE
    intro h
    have hv := h.dotProduct_mulVec_nonneg ![1, 0]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hv

/-- Concrete witness: constant real hexapole `k₃ ≡ 1` on `[0, 1]` yields `hexQuadForm = 1 / 3`
(attaining Theorem 6.1(ii)'s sharp constant `1/3` with equality). -/
theorem witness_hexQuadForm_const :
    (hexQuadForm (fun _ => (1 : ℂ)) 1).re = 1 / 3 := by
  unfold hexQuadForm
  have hinner : ∀ z ∈ Set.uIcc (0 : ℝ) 1,
      (∫ s in (0 : ℝ)..1, ((|z - s| : ℝ) : ℂ) * (1 : ℂ) * star (1 : ℂ)) =
      (((z ^ 2 - z + 1 / 2 : ℝ) : ℂ)) := by
    intro z hz
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hz
    have h1 : ∀ s : ℝ, ((|z - s| : ℝ) : ℂ) * 1 * star (1 : ℂ) = ((|z - s| : ℝ) : ℂ) := by
      intro s; simp
    simp_rw [h1]
    rw [intervalIntegral.integral_ofReal]
    congr 1
    have hcont : Continuous (fun s : ℝ => |z - s|) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 z) (hcont.intervalIntegrable z 1)]
    have hleft : ∫ s in (0 : ℝ)..z, |z - s| = z ^ 2 / 2 := by
      have heq : EqOn (fun s => |z - s|) (fun s => z - s) (Set.uIcc 0 z) := by
        intro s hs
        rw [Set.uIcc_of_le hz.1] at hs
        exact abs_of_nonneg (sub_nonneg.mpr hs.2)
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
    have hright : ∫ s in z..(1 : ℝ), |z - s| = (1 - z) ^ 2 / 2 := by
      have heq : EqOn (fun s => |z - s|) (fun s => s - z) (Set.uIcc z 1) := by
        intro s hs
        rw [Set.uIcc_of_le hz.2] at hs
        dsimp only
        rw [abs_sub_comm]
        exact abs_of_nonneg (sub_nonneg.mpr hs.1)
      rw [intervalIntegral.integral_congr heq]
      have hF : ∀ s ∈ Set.uIcc z (1 : ℝ), HasDerivAt (fun t => t ^ 2 / 2 - z * t) (s - z) s := by
        intro s _
        have h' : HasDerivAt (fun t : ℝ => t ^ 2 / 2 - z * t)
            ((2 : ℕ) * s ^ (2 - 1) / 2 - z * 1) s :=
          ((hasDerivAt_pow 2 s).div_const 2).sub ((hasDerivAt_id s).const_mul z)
        have hval : (2 : ℕ) * s ^ (2 - 1) / 2 - z * 1 = s - z := by push_cast; ring
        rwa [hval] at h'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((continuous_id.sub continuous_const).intervalIntegrable z 1)]
      ring
    rw [hleft, hright]
    ring
  rw [intervalIntegral.integral_congr hinner]
  rw [intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_re]
  have hF : ∀ z ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => t ^ 3 / 3 - t ^ 2 / 2 + t / 2) (z ^ 2 - z + 1 / 2) z := by
    intro z _
    have h' : HasDerivAt (fun t : ℝ => t ^ 3 / 3 - t ^ 2 / 2 + t / 2)
        ((3 : ℕ) * z ^ (3 - 1) / 3 - (2 : ℕ) * z ^ (2 - 1) / 2 + 1 / 2) z :=
      (((hasDerivAt_pow 3 z).div_const 3).sub ((hasDerivAt_pow 2 z).div_const 2)).add
        ((hasDerivAt_id z).div_const 2)
    have hval : (3 : ℕ) * z ^ (3 - 1) / 3 - (2 : ℕ) * z ^ (2 - 1) / 2 + 1 / 2 =
        z ^ 2 - z + 1 / 2 := by push_cast; ring
    rwa [hval] at h'
  have hc : Continuous (fun z : ℝ => z ^ 2 - z + 1 / 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable 0 1)]
  norm_num

end ChargedParticleOptics
