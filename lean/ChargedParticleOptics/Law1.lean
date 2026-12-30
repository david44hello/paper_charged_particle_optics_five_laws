-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ChargedParticleOptics.Defs
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Law 1: 3D Clear-Bore Quantitative Scherzer and Coupled Aberration Laws

Formalizes all five parts of Theorem 3.1 (`thm:law1`):
- Part (i): Exact `C_c = ∫ (h')²`, zero-boundary-term one-parameter `C_s` family
  (Eqs. `eq:Cc_round`, `eq:Cs_family`), and coupled `(C_s, C_c)` general Pareto bound
  (Eq. `eq:pareto_general`)
- Part (ii): Sturm–Picone slope and `L^p` comparison envelope principle
- Part (iii): Universal immersed-inclusive Scherzer floors `C_c ≥ (π / (4 κ_max)) (1 + |M|⁻²)`,
  `C_s ≥ (5π / (128 κ_max)) (1 + |M|⁻⁴)`, one-parameter Pareto family, exact interior
  maximizer `b*`, three-term closed-form envelope, and product lower bound
  (Eqs. `eq:univ_Cc`–`eq:pareto_product`), for both finite real imaging and collimation
- Part (iv): 3D clear-bore excesses for field-free and low-field specimens (`Φ_c(Λ, η)`,
  `Φ_s(Λ, η)`, strict excess over `π/4` and `5π/128`, and exact large-bore `√(Λ / c_g)` scaling)
- Part (v): Closed-form 3D clear-bore excesses for immersed unipolar collimating lenses:
  crossover-independent Harnack–Tretner geometric floor `C_c ≥ R / (2 j_{0,1})`
  (and finite-imaging `|1 - |M|⁻²|`), and monotone-collimating floors `Φ_imm(Λ) > π/4`
  and `Φ_{s,imm}(Λ)` (Eqs. `eq:harnack_tretner`–`eq:imm_Cs`)
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace ChargedParticleOptics

/-! ### Auxiliary Calculus and ODE Helpers -/

private lemma interval_cauchy_schwarz
    {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ z in a..b, f z * g z) ^ 2 ≤
      (∫ z in a..b, (f z) ^ 2) * (∫ z in a..b, (g z) ^ 2) := by
  have iA : IntervalIntegrable (fun z => (f z) ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have iB : IntervalIntegrable (fun z => (g z) ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have iAB : IntervalIntegrable (fun z => f z * g z) volume a b :=
    (hf.mul hg).intervalIntegrable_of_Icc hab
  set A := ∫ z in a..b, (f z) ^ 2
  set B := ∫ z in a..b, f z * g z
  set C := ∫ z in a..b, (g z) ^ 2
  have hq : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have hnn : 0 ≤ ∫ z in a..b, (t * f z - g z) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
    have hexp : ∀ z, (t * f z - g z) ^ 2 = t ^ 2 * (f z) ^ 2 - 2 * t * (f z * g z) + (g z) ^ 2 :=
      fun z => by ring
    simp_rw [hexp] at hnn
    rw [intervalIntegral.integral_add ((iA.const_mul (t ^ 2)).sub (iAB.const_mul (2 * t))) iB,
        intervalIntegral.integral_sub (iA.const_mul (t ^ 2)) (iAB.const_mul (2 * t)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hne
      have := hq ((C + 1) / (2 * B))
      rw [hA0, mul_zero, zero_sub] at this
      have hsimpl : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hne]
      linarith
    rw [hB0, hA0]; norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have := hq (B / A)
    have hsimpl : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hA_pos.ne']; ring
    rw [hsimpl] at this
    have := (div_le_iff₀ hA_pos).mp (sub_nonneg.mp this)
    linarith

private lemma ode_uniqueness_zero
    {a b z0 : ℝ} (hab : a ≤ b) (hz0 : z0 ∈ Icc a b)
    {κ h h' h'' : ℝ → ℝ}
    (hh : ∀ z ∈ Icc a b, HasDerivAt h (h' z) z)
    (hh' : ∀ z ∈ Icc a b, HasDerivAt h' (h'' z) z)
    (hode : ∀ z ∈ Icc a b, h'' z + (κ z) ^ 2 * h z = 0)
    (hκ_cont : ContinuousOn κ (Icc a b))
    (h0 : h z0 = 0) (h'0 : h' z0 = 0) :
    ∀ z ∈ Icc a b, h z = 0 ∧ h' z = 0 := by
  -- Bounded |κ| ≤ M on compact [a, b]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Icc a b, |κ z| ≤ M := by
    have hne : (Icc a b).Nonempty := ⟨z0, hz0⟩
    obtain ⟨zm, hzm, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hκ_cont.abs
    exact ⟨|κ zm|, abs_nonneg _, fun z hz => hmax hz⟩
  set C := 1 + M ^ 2
  have hC : 0 < C := by positivity
  set E := fun z => (h' z) ^ 2 + (h z) ^ 2
  have hE_deriv : ∀ z ∈ Icc a b, HasDerivAt E (2 * (1 - (κ z) ^ 2) * h z * h' z) z := by
    intro z hz
    have h1 := ((hh' z hz).pow 2).add ((hh z hz).pow 2)
    have hh'' : h'' z = -(κ z) ^ 2 * h z := by linarith [hode z hz]
    have hval : (2 : ℕ) * (h' z) ^ (2 - 1) * h'' z + (2 : ℕ) * (h z) ^ (2 - 1) * h' z =
        2 * (1 - (κ z) ^ 2) * h z * h' z := by rw [hh'']; push_cast; ring
    rwa [hval] at h1
  have hE_bound : ∀ z ∈ Icc a b, |2 * (1 - (κ z) ^ 2) * h z * h' z| ≤ C * E z := by
    intro z hz
    have hκ2 : (κ z) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM.2 z hz) 2
    have h1k : |1 - (κ z) ^ 2| ≤ C := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (κ z)]
    have h2hh : 2 * |h z| * |h' z| ≤ E z := by
      simp only [E]; nlinarith [sq_nonneg (|h z| - |h' z|), sq_abs (h z), sq_abs (h' z)]
    have habs : |2 * (1 - (κ z) ^ 2) * h z * h' z| = |1 - (κ z) ^ 2| * (2 * |h z| * |h' z|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    rw [habs]
    exact mul_le_mul h1k h2hh (by positivity) hC.le
  have hE0 : E z0 = 0 := by simp [E, h0, h'0]
  intro z hz
  have hEz : E z = 0 := by
    by_cases hle : z0 ≤ z
    · set φ := fun t => E t * Real.exp (-C * (t - z0))
      have hφ_anti : AntitoneOn φ (Icc z0 z) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc z0 z)
        · exact fun t ht =>
            ((hE_deriv t ⟨le_trans hz0.1 ht.1, le_trans ht.2 hz.2⟩).continuousAt.mul
              ((by fun_prop : Continuous fun x : ℝ => Real.exp (-C * (x - z0))).continuousAt)).continuousWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have htab : t ∈ Icc a b := ⟨le_trans hz0.1 ht.1.le, le_trans ht.2.le hz.2⟩
          exact ((hE_deriv t htab).mul
            (((hasDerivAt_id t).sub_const z0).const_mul (-C) |>.exp)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have htab : t ∈ Icc a b := ⟨le_trans hz0.1 ht.1.le, le_trans ht.2.le hz.2⟩
          have hd : HasDerivAt φ
              ((2 * (1 - (κ t) ^ 2) * h t * h' t - C * E t) * Real.exp (-C * (t - z0))) t := by
            have hlin : HasDerivAt (fun x : ℝ => -C * (x - z0)) (-C) t := by
              simpa using ((hasDerivAt_id t).sub_const z0).const_mul (-C)
            have h1 := (hE_deriv t htab).mul hlin.exp
            have hval : 2 * (1 - (κ t) ^ 2) * h t * h' t * Real.exp (-C * (t - z0)) +
                E t * (Real.exp (-C * (t - z0)) * (-C)) =
                (2 * (1 - (κ t) ^ 2) * h t * h' t - C * E t) * Real.exp (-C * (t - z0)) := by ring
            rwa [hval] at h1
          rw [hd.deriv]
          have hb := (abs_le.mp (hE_bound t htab)).2
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
      have hle_phi : φ z ≤ φ z0 := hφ_anti (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
      simp only [φ, hE0, zero_mul] at hle_phi
      have hexp : 0 < Real.exp (-C * (z - z0)) := Real.exp_pos _
      have hnn : 0 ≤ E z := by simp only [E]; positivity
      nlinarith
    · push Not at hle
      set φ := fun t => E t * Real.exp (C * (t - z0))
      have hφ_mono : MonotoneOn φ (Icc z z0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc z z0)
        · exact fun t ht =>
            ((hE_deriv t ⟨le_trans hz.1 ht.1, le_trans ht.2 hz0.2⟩).continuousAt.mul
              ((by fun_prop : Continuous fun x : ℝ => Real.exp (C * (x - z0))).continuousAt)).continuousWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have htab : t ∈ Icc a b := ⟨le_trans hz.1 ht.1.le, le_trans ht.2.le hz0.2⟩
          exact ((hE_deriv t htab).mul
            (((hasDerivAt_id t).sub_const z0).const_mul C |>.exp)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have htab : t ∈ Icc a b := ⟨le_trans hz.1 ht.1.le, le_trans ht.2.le hz0.2⟩
          have hd : HasDerivAt φ
              ((2 * (1 - (κ t) ^ 2) * h t * h' t + C * E t) * Real.exp (C * (t - z0))) t := by
            have hlin : HasDerivAt (fun x : ℝ => C * (x - z0)) C t := by
              simpa using ((hasDerivAt_id t).sub_const z0).const_mul C
            have h1 := (hE_deriv t htab).mul hlin.exp
            have hval : 2 * (1 - (κ t) ^ 2) * h t * h' t * Real.exp (C * (t - z0)) +
                E t * (Real.exp (C * (t - z0)) * C) =
                (2 * (1 - (κ t) ^ 2) * h t * h' t + C * E t) * Real.exp (C * (t - z0)) := by ring
            rwa [hval] at h1
          rw [hd.deriv]
          have hb := (abs_le.mp (hE_bound t htab)).1
          exact mul_nonneg (by linarith) (Real.exp_pos _).le
      have hle_phi : φ z ≤ φ z0 := hφ_mono (left_mem_Icc.mpr hle.le) (right_mem_Icc.mpr hle.le) hle.le
      simp only [φ, hE0, zero_mul] at hle_phi
      have hexp : 0 < Real.exp (C * (z - z0)) := Real.exp_pos _
      have hnn : 0 ≤ E z := by simp only [E]; positivity
      nlinarith
  simp only [E] at hEz
  exact ⟨by nlinarith [sq_nonneg (h z), sq_nonneg (h' z)],
         by nlinarith [sq_nonneg (h z), sq_nonneg (h' z)]⟩

private lemma integral_cos_sq_half_pi :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ) ^ 2 = Real.pi / 4 := by
  have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t => t / 2 + Real.sin (2 * t) / 4) ((Real.cos θ) ^ 2) θ := by
    intro θ _
    have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 θ := by
      simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
    have hsin : HasDerivAt (fun t => Real.sin (2 * t)) (Real.cos (2 * θ) * 2) θ :=
      (Real.hasDerivAt_sin (2 * θ)).comp θ h2
    have hadd := ((hasDerivAt_id θ).div_const 2).add (hsin.div_const 4)
    have hval : 1 / 2 + Real.cos (2 * θ) * 2 / 4 = (Real.cos θ) ^ 2 := by
      linarith [Real.cos_two_mul θ]
    rwa [hval] at hadd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((Real.continuous_cos.pow 2).intervalIntegrable 0 (Real.pi / 2))]
  have h2 : 2 * (Real.pi / 2) = Real.pi := by ring
  rw [h2, Real.sin_pi]
  simp; ring

private lemma integral_cos_cube_half_pi :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ) ^ 3 = 2 / 3 := by
  have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t => Real.sin t - (Real.sin t) ^ 3 / 3) ((Real.cos θ) ^ 3) θ := by
    intro θ _
    have hsub := (Real.hasDerivAt_sin θ).sub (((Real.hasDerivAt_sin θ).pow 3).div_const 3)
    convert hsub using 1
    have hsc := Real.sin_sq_add_cos_sq θ
    push_cast
    linear_combination Real.cos θ * hsc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((Real.continuous_cos.pow 3).intervalIntegrable 0 (Real.pi / 2))]
  simp [Real.sin_pi_div_two, Real.sin_zero]; ring

private lemma integral_cos_fourth_half_pi :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ) ^ 4 = 3 * Real.pi / 16 := by
  have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t => 3 * t / 8 + Real.sin (2 * t) / 4 + Real.sin (4 * t) / 32)
        ((Real.cos θ) ^ 4) θ := by
    intro θ _
    have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 θ := by
      simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
    have h4 : HasDerivAt (fun t : ℝ => 4 * t) 4 θ := by
      simpa using (hasDerivAt_id θ).const_mul (4 : ℝ)
    have hadd := (((hasDerivAt_id θ).const_mul 3).div_const 8).add
      (((Real.hasDerivAt_sin (2 * θ)).comp θ h2).div_const 4) |>.add
      (((Real.hasDerivAt_sin (4 * θ)).comp θ h4).div_const 32)
    have hval : 3 * 1 / 8 + Real.cos (2 * θ) * 2 / 4 + Real.cos (4 * θ) * 4 / 32 = (Real.cos θ) ^ 4 := by
      have hc2 := Real.cos_two_mul θ
      have hc4 : Real.cos (4 * θ) = 2 * (Real.cos (2 * θ)) ^ 2 - 1 := by
        rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
      nlinarith
    rwa [hval] at hadd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((Real.continuous_cos.pow 4).intervalIntegrable 0 (Real.pi / 2))]
  have h2 : 2 * (Real.pi / 2) = Real.pi := by ring
  have h4 : 4 * (Real.pi / 2) = 2 * Real.pi := by ring
  rw [h2, h4, Real.sin_pi, Real.sin_two_pi]
  simp; ring

/-! ### Part (i): Exact Identities and One-Parameter Scherzer Family -/

/-- Theorem 3.1(i), Eq. `eq:Cc_round`. -/
theorem law1_Cc_eq_integral_h'_sq
    {z_o z_i : ℝ} (hzi : z_o < z_i)
    {κ h h' h'' : ℝ → ℝ}
    (hh : ∀ z ∈ Icc z_o z_i, HasDerivAt h (h' z) z)
    (hh' : ∀ z ∈ Icc z_o z_i, HasDerivAt h' (h'' z) z)
    (hode : ∀ z ∈ Icc z_o z_i, h'' z + (κ z) ^ 2 * h z = 0)
    (hκ_cont : ContinuousOn κ (Icc z_o z_i))
    (hh'_cont : ContinuousOn h' (Icc z_o z_i))
    (hzo : h z_o = 0) (hzi0 : h z_i = 0) :
    CcRound κ h z_o z_i = ∫ z in z_o..z_i, (h' z) ^ 2 := by
  unfold CcRound
  have hh_cont : ContinuousOn h (Icc z_o z_i) := fun z hz => (hh z hz).continuousAt.continuousWithinAt
  have hF : ∀ z ∈ Set.uIcc z_o z_i,
      HasDerivAt (fun t => -(h' t * h t)) ((κ z) ^ 2 * (h z) ^ 2 - (h' z) ^ 2) z := by
    intro z hz
    rw [Set.uIcc_of_le hzi.le] at hz
    have h1 := ((hh' z hz).mul (hh z hz)).neg
    have hh'' : h'' z = -(κ z) ^ 2 * h z := by linarith [hode z hz]
    have hval : -(h'' z * h z + h' z * h' z) = (κ z) ^ 2 * (h z) ^ 2 - (h' z) ^ 2 := by
      rw [hh'']; ring
    rwa [hval] at h1
  have i1 : IntervalIntegrable (fun z => (κ z) ^ 2 * (h z) ^ 2) volume z_o z_i :=
    ((hκ_cont.pow 2).mul (hh_cont.pow 2)).intervalIntegrable_of_Icc hzi.le
  have i2 : IntervalIntegrable (fun z => (h' z) ^ 2) volume z_o z_i :=
    (hh'_cont.pow 2).intervalIntegrable_of_Icc hzi.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (i1.sub i2)
  simp only [hzo, hzi0, mul_zero, neg_zero, sub_self] at hftc
  rw [intervalIntegral.integral_sub i1 i2] at hftc
  linarith

/-- Theorem 3.1(i), Eq. `eq:Cs_family`: Zero-boundary-term one-parameter Scherzer family. -/
theorem law1_Cs_family_identity
    {z_o z_i : ℝ} (hzi : z_o < z_i) (b : ℝ)
    {κ κ' κ'' h h' h'' : ℝ → ℝ}
    (hh : ∀ z ∈ Icc z_o z_i, HasDerivAt h (h' z) z)
    (hh' : ∀ z ∈ Icc z_o z_i, HasDerivAt h' (h'' z) z)
    (hκ : ∀ z ∈ Icc z_o z_i, HasDerivAt κ (κ' z) z)
    (hκ' : ∀ z ∈ Icc z_o z_i, HasDerivAt κ' (κ'' z) z)
    (hode : ∀ z ∈ Icc z_o z_i, h'' z + (κ z) ^ 2 * h z = 0)
    (hκ'_cont : ContinuousOn κ' (Icc z_o z_i))
    (hκ''_cont : ContinuousOn κ'' (Icc z_o z_i))
    (hh'_cont : ContinuousOn h' (Icc z_o z_i))
    (hzo : h z_o = 0) (hzi0 : h z_i = 0) :
    CsRound κ κ'' h h' z_o z_i = ∫ z in z_o..z_i, CsFamilyIntegrand b κ κ' h h' z := by
  unfold CsRound
  have hh_cont : ContinuousOn h (Icc z_o z_i) := fun z hz => (hh z hz).continuousAt.continuousWithinAt
  have hκ_cont : ContinuousOn κ (Icc z_o z_i) := fun z hz => (hκ z hz).continuousAt.continuousWithinAt
  set Bb : ℝ → ℝ := fun t =>
    -(1 / 2 : ℝ) * κ t * κ' t * (h t) ^ 4 + b * (κ t) ^ 2 * (h t) ^ 3 * h' t +
      (1 / 2 : ℝ) * h t * (h' t) ^ 3
  have hF : ∀ z ∈ Set.uIcc z_o z_i,
      HasDerivAt Bb
        (((1 / 2 : ℝ) * (h' z) ^ 4 + (κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2 +
          (1 / 2 : ℝ) * (κ z) ^ 4 * (h z) ^ 4 - (1 / 2 : ℝ) * (κ z) * (κ'' z) * (h z) ^ 4) -
         CsFamilyIntegrand b κ κ' h h' z) z := by
    intro z hz
    rw [Set.uIcc_of_le hzi.le] at hz
    have hd1 : HasDerivAt (fun t => -(1 / 2 : ℝ) * κ t * κ' t * (h t) ^ 4)
        (((-(1 / 2 : ℝ) * κ' z) * κ' z + (-(1 / 2 : ℝ) * κ z) * κ'' z) * (h z) ^ 4 +
          (-(1 / 2 : ℝ) * κ z * κ' z) * ((4 : ℕ) * (h z) ^ (4 - 1) * h' z)) z :=
      (((hκ z hz).const_mul (-(1 / 2 : ℝ))).mul (hκ' z hz)).mul ((hh z hz).pow 4)
    have hd2 : HasDerivAt (fun t => b * (κ t) ^ 2 * (h t) ^ 3 * h' t)
        (((b * ((2 : ℕ) * (κ z) ^ (2 - 1) * κ' z)) * (h z) ^ 3 +
          (b * (κ z) ^ 2) * ((3 : ℕ) * (h z) ^ (3 - 1) * h' z)) * h' z +
          (b * (κ z) ^ 2 * (h z) ^ 3) * h'' z) z :=
      ((((hκ z hz).pow 2).const_mul b).mul ((hh z hz).pow 3)).mul (hh' z hz)
    have hd3 : HasDerivAt (fun t => (1 / 2 : ℝ) * h t * (h' t) ^ 3)
        (((1 / 2 : ℝ) * h' z) * (h' z) ^ 3 +
          ((1 / 2 : ℝ) * h z) * ((3 : ℕ) * (h' z) ^ (3 - 1) * h'' z)) z :=
      ((hh z hz).const_mul (1 / 2 : ℝ)).mul ((hh' z hz).pow 3)
    have hsum := (hd1.add hd2).add hd3
    have hh'' : h'' z = -(κ z) ^ 2 * h z := by linarith [hode z hz]
    have hval :
        (((-(1 / 2 : ℝ) * κ' z) * κ' z + (-(1 / 2 : ℝ) * κ z) * κ'' z) * (h z) ^ 4 +
          (-(1 / 2 : ℝ) * κ z * κ' z) * ((4 : ℕ) * (h z) ^ (4 - 1) * h' z)) +
        (((b * ((2 : ℕ) * (κ z) ^ (2 - 1) * κ' z)) * (h z) ^ 3 +
          (b * (κ z) ^ 2) * ((3 : ℕ) * (h z) ^ (3 - 1) * h' z)) * h' z +
          (b * (κ z) ^ 2 * (h z) ^ 3) * h'' z) +
        (((1 / 2 : ℝ) * h' z) * (h' z) ^ 3 +
          ((1 / 2 : ℝ) * h z) * ((3 : ℕ) * (h' z) ^ (3 - 1) * h'' z)) =
        ((1 / 2 : ℝ) * (h' z) ^ 4 + (κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2 +
          (1 / 2 : ℝ) * (κ z) ^ 4 * (h z) ^ 4 - (1 / 2 : ℝ) * (κ z) * (κ'' z) * (h z) ^ 4) -
        CsFamilyIntegrand b κ κ' h h' z := by
      unfold CsFamilyIntegrand
      rw [hh'']; push_cast; ring
    rwa [hval] at hsum
  have i1 : IntervalIntegrable
      (fun z => (1 / 2 : ℝ) * (h' z) ^ 4 + (κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2 +
        (1 / 2 : ℝ) * (κ z) ^ 4 * (h z) ^ 4 - (1 / 2 : ℝ) * (κ z) * (κ'' z) * (h z) ^ 4)
      volume z_o z_i := by
    have hc : ContinuousOn
        (fun z => (1 / 2 : ℝ) * (h' z) ^ 4 + (κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2 +
          (1 / 2 : ℝ) * (κ z) ^ 4 * (h z) ^ 4 - (1 / 2 : ℝ) * (κ z) * (κ'' z) * (h z) ^ 4)
        (Icc z_o z_i) :=
      ((((hh'_cont.pow 4).const_mul (1 / 2 : ℝ)).add
        (((hκ_cont.pow 2).mul (hh_cont.pow 2)).mul (hh'_cont.pow 2))).add
        (((hκ_cont.pow 4).const_mul (1 / 2 : ℝ)).mul (hh_cont.pow 4))).sub
        (((hκ_cont.const_mul (1 / 2 : ℝ)).mul hκ''_cont).mul (hh_cont.pow 4))
    exact hc.intervalIntegrable_of_Icc hzi.le
  have i2 : IntervalIntegrable (CsFamilyIntegrand b κ κ' h h') volume z_o z_i := by
    have hc : ContinuousOn (CsFamilyIntegrand b κ κ' h h') (Icc z_o z_i) := by
      unfold CsFamilyIntegrand
      exact ((((((hκ'_cont.mul hh_cont).add
          ((hκ_cont.const_mul (2 - 2 * b)).mul hh'_cont)).pow 2).const_mul (1 / 2 : ℝ)).mul
          (hh_cont.pow 2)).add
        ((((hκ_cont.pow 2).const_mul (1 / 2 + b - 2 * b ^ 2)).mul (hh_cont.pow 2)).mul
          (hh'_cont.pow 2))).add
        (((hκ_cont.pow 4).const_mul (1 / 2 + b)).mul (hh_cont.pow 4))
    exact hc.intervalIntegrable_of_Icc hzi.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (i1.sub i2)
  have hB0 : Bb z_o = 0 := by simp [Bb, hzo]
  have hBi : Bb z_i = 0 := by simp [Bb, hzi0]
  rw [hB0, hBi, sub_self, intervalIntegral.integral_sub i1 i2] at hftc
  linarith

private lemma law1_integral_h'_fourth_identity
    {z_o z_i : ℝ} (hzi : z_o < z_i)
    {κ h h' h'' : ℝ → ℝ}
    (hh : ∀ z ∈ Icc z_o z_i, HasDerivAt h (h' z) z)
    (hh' : ∀ z ∈ Icc z_o z_i, HasDerivAt h' (h'' z) z)
    (hode : ∀ z ∈ Icc z_o z_i, h'' z + (κ z) ^ 2 * h z = 0)
    (hκ_cont : ContinuousOn κ (Icc z_o z_i))
    (hh'_cont : ContinuousOn h' (Icc z_o z_i))
    (hzo : h z_o = 0) (hzi0 : h z_i = 0) :
    ∫ z in z_o..z_i, (κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2 =
      (1 / 3 : ℝ) * ∫ z in z_o..z_i, (h' z) ^ 4 := by
  have hh_cont : ContinuousOn h (Icc z_o z_i) := fun z hz => (hh z hz).continuousAt.continuousWithinAt
  have hF : ∀ z ∈ Set.uIcc z_o z_i,
      HasDerivAt (fun t => h t * (h' t) ^ 3)
        ((h' z) ^ 4 - 3 * ((κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2)) z := by
    intro z hz
    rw [Set.uIcc_of_le hzi.le] at hz
    have h1 := (hh z hz).mul ((hh' z hz).pow 3)
    have hh'' : h'' z = -(κ z) ^ 2 * h z := by linarith [hode z hz]
    convert h1 using 1
    simp only [Pi.pow_apply]
    rw [hh'']; push_cast; ring
  have i1 : IntervalIntegrable (fun z => (h' z) ^ 4) volume z_o z_i :=
    (hh'_cont.pow 4).intervalIntegrable_of_Icc hzi.le
  have i2 : IntervalIntegrable (fun z => (κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2) volume z_o z_i :=
    (((hκ_cont.pow 2).mul (hh_cont.pow 2)).mul (hh'_cont.pow 2)).intervalIntegrable_of_Icc hzi.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (i1.sub (i2.const_mul 3))
  simp only [hzo, hzi0, zero_mul, sub_self] at hftc
  rw [intervalIntegral.integral_sub i1 (i2.const_mul 3), intervalIntegral.integral_const_mul] at hftc
  linarith

private lemma law1_integral_identities
    {z_o z_star z_i : ℝ} (hz_star : z_o < z_star) (hz_le : z_star ≤ z_i)
    {κ h h' h'' : ℝ → ℝ}
    (hh : ∀ z ∈ Icc z_o z_i, HasDerivAt h (h' z) z)
    (hh' : ∀ z ∈ Icc z_o z_i, HasDerivAt h' (h'' z) z)
    (hode : ∀ z ∈ Icc z_o z_i, h'' z + (κ z) ^ 2 * h z = 0)
    (hκ_cont : ContinuousOn κ (Icc z_o z_i))
    (hh'_cont : ContinuousOn h' (Icc z_o z_i))
    (hzo : h z_o = 0) (hzi0 : h z_i = 0) (h'zstar : h' z_star = 0) :
    (∫ z in z_o..z_i, (κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2 =
      (1 / 3 : ℝ) * ∫ z in z_o..z_i, (h' z) ^ 4) ∧
    (∫ z in z_o..z_star, (κ z) ^ 2 * (h z) ^ 2 * h' z =
      (1 / 2 : ℝ) * ∫ z in z_o..z_star, (h' z) ^ 3) := by
  have hzi : z_o < z_i := lt_of_lt_of_le hz_star hz_le
  have hh_cont : ContinuousOn h (Icc z_o z_i) := fun z hz => (hh z hz).continuousAt.continuousWithinAt
  constructor
  · exact law1_integral_h'_fourth_identity hzi hh hh' hode hκ_cont hh'_cont hzo hzi0
  · have hsub : Icc z_o z_star ⊆ Icc z_o z_i := Icc_subset_Icc_right hz_le
    have hF : ∀ z ∈ Set.uIcc z_o z_star,
        HasDerivAt (fun t => -(1 / 2 : ℝ) * h t * (h' t) ^ 2)
          ((κ z) ^ 2 * (h z) ^ 2 * h' z - (1 / 2 : ℝ) * (h' z) ^ 3) z := by
      intro z hz
      rw [Set.uIcc_of_le hz_star.le] at hz
      have h1 := ((hh z (hsub hz)).const_mul (-(1 / 2 : ℝ))).mul ((hh' z (hsub hz)).pow 2)
      have hh'' : h'' z = -(κ z) ^ 2 * h z := by linarith [hode z (hsub hz)]
      convert h1 using 1
      simp only [Pi.pow_apply]
      rw [hh'']; push_cast; ring
    have i1 : IntervalIntegrable (fun z => (κ z) ^ 2 * (h z) ^ 2 * h' z) volume z_o z_star :=
      ((((hκ_cont.mono hsub).pow 2).mul ((hh_cont.mono hsub).pow 2)).mul
        (hh'_cont.mono hsub)).intervalIntegrable_of_Icc hz_star.le
    have i2 : IntervalIntegrable (fun z => (h' z) ^ 3) volume z_o z_star :=
      ((hh'_cont.mono hsub).pow 3).intervalIntegrable_of_Icc hz_star.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (i1.sub (i2.const_mul (1 / 2 : ℝ)))
    simp only [hzo, h'zstar, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, sub_self] at hftc
    rw [intervalIntegral.integral_sub i1 (i2.const_mul (1 / 2 : ℝ)),
        intervalIntegral.integral_const_mul] at hftc
    linarith

/-- Theorem 3.1(i), Eq. `eq:pareto_general`. -/
theorem law1_pareto_general
    {z_o z_star z_i : ℝ} (hz_star : z_o < z_star) (hz_le : z_star ≤ z_i)
    {b : ℝ} (hb_lo : (1 - Real.sqrt 5) / 4 ≤ b) (hb_hi : b ≤ (1 + Real.sqrt 5) / 4)
    {κ κ' κ'' h h' h'' : ℝ → ℝ}
    (hh : ∀ z ∈ Icc z_o z_i, HasDerivAt h (h' z) z)
    (hh' : ∀ z ∈ Icc z_o z_i, HasDerivAt h' (h'' z) z)
    (hκ : ∀ z ∈ Icc z_o z_i, HasDerivAt κ (κ' z) z)
    (hκ' : ∀ z ∈ Icc z_o z_i, HasDerivAt κ' (κ'' z) z)
    (hode : ∀ z ∈ Icc z_o z_i, h'' z + (κ z) ^ 2 * h z = 0)
    (hκ'_cont : ContinuousOn κ' (Icc z_o z_i))
    (hκ''_cont : ContinuousOn κ'' (Icc z_o z_i))
    (hh'_cont : ContinuousOn h' (Icc z_o z_i))
    (hzo : h z_o = 0) (h'zo : h' z_o = 1) (hzi0 : h z_i = 0)
    (h'zstar : h' z_star = 0) :
    0 < CcRound κ h z_o z_i ∧
    ((1 / 2 + b - 2 * b ^ 2) / 3) * (∫ z in z_o..z_i, (h' z) ^ 4) +
      ((1 / 2 + b) / (4 * CcRound κ h z_o z_i)) * (∫ z in z_o..z_star, (h' z) ^ 3) ^ 2 ≤
      CsRound κ κ'' h h' z_o z_i := by
  have hzi : z_o < z_i := lt_of_lt_of_le hz_star hz_le
  have hh_cont : ContinuousOn h (Icc z_o z_i) := fun z hz => (hh z hz).continuousAt.continuousWithinAt
  have hκ_cont : ContinuousOn κ (Icc z_o z_i) := fun z hz => (hκ z hz).continuousAt.continuousWithinAt
  have hCc_eq := law1_Cc_eq_integral_h'_sq hzi hh hh' hode hκ_cont hh'_cont hzo hzi0
  have hCc_pos : 0 < CcRound κ h z_o z_i := by
    rw [hCc_eq]
    refine intervalIntegral.integral_pos hzi (hh'_cont.pow 2) (fun _ _ => sq_nonneg _)
      ⟨z_o, left_mem_Icc.mpr hzi.le, by rw [h'zo]; norm_num⟩
  refine ⟨hCc_pos, ?_⟩
  have hCs_eq := law1_Cs_family_identity hzi b hh hh' hκ hκ' hode hκ'_cont hκ''_cont hh'_cont hzo hzi0
  have hids := law1_integral_identities hz_star hz_le hh hh' hode hκ_cont hh'_cont hzo hzi0 h'zstar
  have hb_quad : 0 ≤ 1 / 2 + b - 2 * b ^ 2 := by
    have h1 : 0 ≤ (b - (1 - Real.sqrt 5) / 4) * ((1 + Real.sqrt 5) / 4 - b) :=
      mul_nonneg (sub_nonneg.mpr hb_lo) (sub_nonneg.mpr hb_hi)
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hb_lin : 0 ≤ 1 / 2 + b := by
    have hs5 : Real.sqrt 5 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hsub : Icc z_o z_star ⊆ Icc z_o z_i := Icc_subset_Icc_right hz_le
  have hcs := interval_cauchy_schwarz hz_star.le
    (((hκ_cont.mono hsub).pow 2).mul ((hh_cont.mono hsub).pow 2))
    (hh'_cont.mono hsub)
  have hcs_simpl : ((1 / 2 : ℝ) * ∫ z in z_o..z_star, (h' z) ^ 3) ^ 2 ≤
      (∫ z in z_o..z_i, (κ z) ^ 4 * (h z) ^ 4) * CcRound κ h z_o z_i := by
    have hlhs : ∫ z in z_o..z_star, (κ z) ^ 2 * (h z) ^ 2 * h' z =
        (1 / 2 : ℝ) * ∫ z in z_o..z_star, (h' z) ^ 3 := hids.2
    have hr1 : ∫ z in z_o..z_star, ((κ z) ^ 2 * (h z) ^ 2) ^ 2 ≤
        ∫ z in z_o..z_i, (κ z) ^ 4 * (h z) ^ 4 := by
      have hpow : ∀ z, ((κ z) ^ 2 * (h z) ^ 2) ^ 2 = (κ z) ^ 4 * (h z) ^ 4 := fun z => by ring
      simp_rw [hpow]
      have iL : IntervalIntegrable (fun z => (κ z) ^ 4 * (h z) ^ 4) volume z_o z_star :=
        (((hκ_cont.mono hsub).pow 4).mul ((hh_cont.mono hsub).pow 4)).intervalIntegrable_of_Icc hz_star.le
      have iR : IntervalIntegrable (fun z => (κ z) ^ 4 * (h z) ^ 4) volume z_star z_i :=
        (((hκ_cont.mono (Icc_subset_Icc_left hz_star.le)).pow 4).mul
          ((hh_cont.mono (Icc_subset_Icc_left hz_star.le)).pow 4)).intervalIntegrable_of_Icc hz_le
      have hnn : 0 ≤ ∫ z in z_star..z_i, (κ z) ^ 4 * (h z) ^ 4 :=
        intervalIntegral.integral_nonneg hz_le fun _ _ => by positivity
      linarith [intervalIntegral.integral_add_adjacent_intervals iL iR]
    have hr2 : ∫ z in z_o..z_star, (h' z) ^ 2 ≤ CcRound κ h z_o z_i := by
      rw [hCc_eq]
      have iL : IntervalIntegrable (fun z => (h' z) ^ 2) volume z_o z_star :=
        ((hh'_cont.mono hsub).pow 2).intervalIntegrable_of_Icc hz_star.le
      have iR : IntervalIntegrable (fun z => (h' z) ^ 2) volume z_star z_i :=
        ((hh'_cont.mono (Icc_subset_Icc_left hz_star.le)).pow 2).intervalIntegrable_of_Icc hz_le
      have hnn : 0 ≤ ∫ z in z_star..z_i, (h' z) ^ 2 :=
        intervalIntegral.integral_nonneg hz_le fun _ _ => sq_nonneg _
      linarith [intervalIntegral.integral_add_adjacent_intervals iL iR]
    rw [← hlhs]
    refine le_trans hcs ?_
    exact mul_le_mul hr1 hr2 (intervalIntegral.integral_nonneg hz_star.le fun _ _ => sq_nonneg _)
      (intervalIntegral.integral_nonneg hzi.le fun _ _ => by positivity)
  have h4_ge : (1 / (4 * CcRound κ h z_o z_i)) * (∫ z in z_o..z_star, (h' z) ^ 3) ^ 2 ≤
      ∫ z in z_o..z_i, (κ z) ^ 4 * (h z) ^ 4 := by
    have h1 : (∫ z in z_o..z_star, (h' z) ^ 3) ^ 2 / (4 * CcRound κ h z_o z_i) ≤
        ∫ z in z_o..z_i, (κ z) ^ 4 * (h z) ^ 4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [show ((1 / 2 : ℝ) * ∫ z in z_o..z_star, (h' z) ^ 3) ^ 2 =
        (∫ z in z_o..z_star, (h' z) ^ 3) ^ 2 / 4 by ring]
    linarith [show (1 / (4 * CcRound κ h z_o z_i)) * (∫ z in z_o..z_star, (h' z) ^ 3) ^ 2 =
      (∫ z in z_o..z_star, (h' z) ^ 3) ^ 2 / (4 * CcRound κ h z_o z_i) by ring]
  -- Drop nonnegative square term in CsFamilyIntegrand
  rw [hCs_eq]
  have iA : IntervalIntegrable
      (fun z => (1 / 2 + b - 2 * b ^ 2) * (κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2) volume z_o z_i :=
    ((((hκ_cont.pow 2).const_mul (1 / 2 + b - 2 * b ^ 2)).mul (hh_cont.pow 2)).mul
      (hh'_cont.pow 2)).intervalIntegrable_of_Icc hzi.le
  have iB : IntervalIntegrable
      (fun z => (1 / 2 + b) * (κ z) ^ 4 * (h z) ^ 4) volume z_o z_i :=
    (((hκ_cont.pow 4).const_mul (1 / 2 + b)).mul (hh_cont.pow 4)).intervalIntegrable_of_Icc hzi.le
  have iFull : IntervalIntegrable (CsFamilyIntegrand b κ κ' h h') volume z_o z_i := by
    have hc : ContinuousOn (CsFamilyIntegrand b κ κ' h h') (Icc z_o z_i) := by
      unfold CsFamilyIntegrand
      exact ((((((hκ'_cont.mul hh_cont).add
          ((hκ_cont.const_mul (2 - 2 * b)).mul hh'_cont)).pow 2).const_mul (1 / 2 : ℝ)).mul
          (hh_cont.pow 2)).add
        ((((hκ_cont.pow 2).const_mul (1 / 2 + b - 2 * b ^ 2)).mul (hh_cont.pow 2)).mul
          (hh'_cont.pow 2))).add
        (((hκ_cont.pow 4).const_mul (1 / 2 + b)).mul (hh_cont.pow 4))
    exact hc.intervalIntegrable_of_Icc hzi.le
  have hdrop : ∫ z in z_o..z_i,
      ((1 / 2 + b - 2 * b ^ 2) * (κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2 +
       (1 / 2 + b) * (κ z) ^ 4 * (h z) ^ 4) ≤
      ∫ z in z_o..z_i, CsFamilyIntegrand b κ κ' h h' z := by
    refine intervalIntegral.integral_mono_on hzi.le (iA.add iB) iFull fun z _ => ?_
    unfold CsFamilyIntegrand
    have hsq : 0 ≤ (1 / 2 : ℝ) * (κ' z * h z + (2 - 2 * b) * κ z * h' z) ^ 2 * (h z) ^ 2 := by
      positivity
    linarith
  rw [intervalIntegral.integral_add iA iB] at hdrop
  have hA_eq : ∫ z in z_o..z_i, (1 / 2 + b - 2 * b ^ 2) * (κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2 =
      ((1 / 2 + b - 2 * b ^ 2) / 3) * ∫ z in z_o..z_i, (h' z) ^ 4 := by
    have hr : (fun z => (1 / 2 + b - 2 * b ^ 2) * (κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2) =
        fun z => (1 / 2 + b - 2 * b ^ 2) * ((κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2) := by
      funext z; ring
    rw [hr, intervalIntegral.integral_const_mul, hids.1]; ring
  have hB_eq : ∫ z in z_o..z_i, (1 / 2 + b) * (κ z) ^ 4 * (h z) ^ 4 =
      (1 / 2 + b) * ∫ z in z_o..z_i, (κ z) ^ 4 * (h z) ^ 4 := by
    have hr : (fun z => (1 / 2 + b) * (κ z) ^ 4 * (h z) ^ 4) =
        fun z => (1 / 2 + b) * ((κ z) ^ 4 * (h z) ^ 4) := by funext z; ring
    rw [hr, intervalIntegral.integral_const_mul]
  rw [hA_eq, hB_eq] at hdrop
  have hB_ge : ((1 / 2 + b) / (4 * CcRound κ h z_o z_i)) * (∫ z in z_o..z_star, (h' z) ^ 3) ^ 2 ≤
      (1 / 2 + b) * ∫ z in z_o..z_i, (κ z) ^ 4 * (h z) ^ 4 := by
    have hm := mul_le_mul_of_nonneg_left h4_ge hb_lin
    linarith [show (1 / 2 + b) * (1 / (4 * CcRound κ h z_o z_i) * (∫ z in z_o..z_star, (h' z) ^ 3) ^ 2) =
      (1 / 2 + b) / (4 * CcRound κ h z_o z_i) * (∫ z in z_o..z_star, (h' z) ^ 3) ^ 2 by ring]
  linarith

/-! ### Part (ii): Sturm–Picone Envelope Comparison Principle -/

/-- Theorem 3.1(ii): Sturm–Picone slope and `L^p` comparison principle. -/
theorem law1_sturm_picone_comparison
    {z_o zbar : ℝ} (hzbar : z_o < zbar)
    {κ kbar h h' h'' hbar hbar' hbar'' : ℝ → ℝ}
    (hh : ∀ z ∈ Icc z_o zbar, HasDerivAt h (h' z) z)
    (hh' : ∀ z ∈ Icc z_o zbar, HasDerivAt h' (h'' z) z)
    (hhbar : ∀ z ∈ Icc z_o zbar, HasDerivAt hbar (hbar' z) z)
    (hhbar' : ∀ z ∈ Icc z_o zbar, HasDerivAt hbar' (hbar'' z) z)
    (hode : ∀ z ∈ Icc z_o zbar, h'' z + (κ z) ^ 2 * h z = 0)
    (hode_bar : ∀ z ∈ Icc z_o zbar, hbar'' z + (kbar z) ^ 2 * hbar z = 0)
    (hκ_cont : ContinuousOn κ (Icc z_o zbar))
    (hkbar_cont : ContinuousOn kbar (Icc z_o zbar))
    (hh'_cont : ContinuousOn h' (Icc z_o zbar))
    (hhbar'_cont : ContinuousOn hbar' (Icc z_o zbar))
    (henv : ∀ z ∈ Icc z_o zbar, |κ z| ≤ kbar z)
    (hzo : h z_o = 0) (h'zo : h' z_o = 1)
    (hbar_zo : hbar z_o = 0) (hbar'_zo : hbar' z_o = 1)
    (hbar_pos : ∀ z ∈ Ioc z_o zbar, 0 < hbar z)
    (hbar'_nonneg : ∀ z ∈ Icc z_o zbar, 0 ≤ hbar' z) :
    (∀ z ∈ Ioc z_o zbar, hbar z ≤ h z ∧ 0 < h z) ∧
    (∀ z ∈ Icc z_o zbar, hbar' z ≤ h' z ∧ 0 ≤ h' z) ∧
    (∀ p : ℝ, 1 ≤ p → ∫ z in z_o..zbar, (hbar' z) ^ p ≤ ∫ z in z_o..zbar, (h' z) ^ p) := by
  have hh_cont : ContinuousOn h (Icc z_o zbar) := fun z hz => (hh z hz).continuousAt.continuousWithinAt
  have hhbar_cont : ContinuousOn hbar (Icc z_o zbar) := fun z hz =>
    (hhbar z hz).continuousAt.continuousWithinAt
  set W := fun z => h' z * hbar z - h z * hbar' z
  have hW_deriv : ∀ z ∈ Icc z_o zbar,
      HasDerivAt W (((kbar z) ^ 2 - (κ z) ^ 2) * h z * hbar z) z := by
    intro z hz
    have h1 := ((hh' z hz).mul (hhbar z hz)).sub ((hh z hz).mul (hhbar' z hz))
    have hh'' : h'' z = -(κ z) ^ 2 * h z := by linarith [hode z hz]
    have hhb'' : hbar'' z = -(kbar z) ^ 2 * hbar z := by linarith [hode_bar z hz]
    have hval : (h'' z * hbar z + h' z * hbar' z) - (h' z * hbar' z + h z * hbar'' z) =
        ((kbar z) ^ 2 - (κ z) ^ 2) * h z * hbar z := by rw [hh'', hhb'']; ring
    rwa [hval] at h1
  have hW0 : W z_o = 0 := by simp [W, hzo, hbar_zo]
  have hk_sq : ∀ z ∈ Icc z_o zbar, (κ z) ^ 2 ≤ (kbar z) ^ 2 := fun z hz => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (henv z hz) 2
  -- Step 1: h > 0 on (z_o, zbar]
  have hh_pos : ∀ z ∈ Ioc z_o zbar, 0 < h z := by
    by_contra hneg
    push Not at hneg
    set S := {z ∈ Ioc z_o zbar | h z ≤ 0}
    have hS_ne : S.Nonempty := by rcases hneg with ⟨z, hz, hle⟩; exact ⟨z, hz, hle⟩
    have hS_bdd : BddBelow S := ⟨z_o, fun z hz => hz.1.1.le⟩
    set z1 := sInf S
    -- Since h(z_o) = 0 and h'(z_o) = 1 > 0, h > 0 on (z_o, z_o + δ)
    have hnear : ∃ δ > 0, ∀ z ∈ Ioo z_o (z_o + δ), 0 < h z := by
      have hts := (hh z_o (left_mem_Icc.mpr hzbar.le)).tendsto_slope_zero_right
      rw [h'zo] at hts
      have hev := (tendsto_order.mp hts).1 (1 / 2 : ℝ) (by norm_num)
      rw [eventually_nhdsWithin_iff] at hev
      rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ_pos, hδ⟩
      refine ⟨δ, hδ_pos, fun z hz => ?_⟩
      have hd : dist (z - z_o) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hz.1)]; linarith [hz.2]
      have hgt := hδ hd (sub_pos.mpr hz.1)
      simp only [slope, vsub_eq_sub, hzo, sub_zero, smul_eq_mul, add_sub_cancel] at hgt
      have hsub_pos : 0 < z - z_o := sub_pos.mpr hz.1
      have : (z - z_o)⁻¹ * h z > 1 / 2 := hgt
      nlinarith [mul_pos hsub_pos (show 0 < (z - z_o)⁻¹ * h z by linarith),
        mul_inv_cancel₀ hsub_pos.ne']
    rcases hnear with ⟨δ, hδ_pos, hδ_pos_h⟩
    have hz1_gt : z_o < z1 := by
      have hle : min (z_o + δ) zbar ≤ z1 := by
        refine le_csInf hS_ne fun z hz => ?_
        by_contra hlt
        push Not at hlt
        have hgt := hδ_pos_h z ⟨hz.1.1, lt_of_lt_of_le hlt (min_le_left _ _)⟩
        linarith [hz.2]
      exact lt_of_lt_of_le (lt_min (by linarith) hzbar) hle
    have hz1_le : z1 ≤ zbar := by
      rcases hS_ne with ⟨z, hz, _⟩
      exact le_trans (csInf_le hS_bdd ⟨hz, ‹_›⟩) hz.2
    have hz1_mem : z1 ∈ Icc z_o zbar := ⟨hz1_gt.le, hz1_le⟩
    -- h > 0 on (z_o, z1)
    have hh_pos_lt : ∀ z ∈ Ioo z_o z1, 0 < h z := by
      intro z hz
      by_contra hle
      push Not at hle
      have hmem : z ∈ S := ⟨⟨hz.1, le_trans hz.2.le hz1_le⟩, hle⟩
      have hle1 : z1 ≤ z := csInf_le hS_bdd hmem
      linarith [hz.2]
    -- By continuity of h at z1, h z1 = 0
    have hh_z1_le : h z1 ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have hca := (hh z1 hz1_mem).continuousAt
      rcases Metric.continuousAt_iff.mp hca (h z1 / 2) (half_pos hgt) with ⟨η, hη_pos, hη⟩
      obtain ⟨z, hzS, hz_lt⟩ := Real.lt_sInf_add_pos hS_ne hη_pos
      have hz_ge : z1 ≤ z := csInf_le hS_bdd hzS
      have hdist : dist z z1 < η := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz_ge)]
        have : z < z1 + η := hz_lt
        linarith
      have h2 := hη hdist
      rw [Real.dist_eq, abs_lt] at h2
      have hzs_le : h z ≤ 0 := hzS.2
      linarith
    have hh_z1_ge : 0 ≤ h z1 := by
      have hca := (hh z1 hz1_mem).continuousAt
      have ht : Tendsto (fun n : ℕ => z1 - (z1 - z_o) / (n + 2 : ℝ)) atTop (𝓝 z1) := by
        have hinv : Tendsto (fun n : ℕ => (z1 - z_o) / (n + 2 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub hinv
      have hcomp : Tendsto (fun n : ℕ => h (z1 - (z1 - z_o) / (n + 2 : ℝ))) atTop (𝓝 (h z1)) :=
        hca.tendsto.comp ht
      refine ge_of_tendsto hcomp (Filter.Eventually.of_forall fun n => ?_)
      have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hsub_pos : 0 < (z1 - z_o) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hz1_gt) (by linarith)
      have hsub_lt : (z1 - z_o) / ((n : ℝ) + 2) < z1 - z_o :=
        (div_lt_iff₀ (by linarith)).mpr (by nlinarith [sub_pos.mpr hz1_gt])
      exact (hh_pos_lt _ ⟨by linarith, by linarith⟩).le
    have hh_z1 : h z1 = 0 := le_antisymm hh_z1_le hh_z1_ge
    -- Since h > 0 on (z_o, z1) and h z1 = 0, h' z1 ≤ 0
    have hh'_z1_le : h' z1 ≤ 0 := by
      have hts := (hh z1 hz1_mem).tendsto_slope_zero_left
      refine le_of_tendsto hts ?_
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr (sub_pos.mpr hz1_gt))] with t ht
      simp only [slope, vsub_eq_sub, hh_z1, sub_zero, smul_eq_mul]
      have hmem : z1 + t ∈ Ioo z_o z1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht.2.le) (hh_pos_lt _ hmem).le
    -- On [z_o, z1], W' ≥ 0 so W z1 ≥ W z_o = 0
    have hW_mono : MonotoneOn W (Icc z_o z1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc z_o z1)
      · exact fun z hz => (hW_deriv z ⟨hz.1, le_trans hz.2 hz1_le⟩).continuousAt.continuousWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        exact (hW_deriv z ⟨hz.1.le, le_trans hz.2.le hz1_le⟩).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        have hzab : z ∈ Icc z_o zbar := ⟨hz.1.le, le_trans hz.2.le hz1_le⟩
        rw [(hW_deriv z hzab).deriv]
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hk_sq z hzab)) (hh_pos_lt z hz).le)
          (hbar_pos z ⟨hz.1, le_trans hz.2.le hz1_le⟩).le
    have hWz1_ge : 0 ≤ W z1 := by
      rw [← hW0]; exact hW_mono (left_mem_Icc.mpr hz1_gt.le) (right_mem_Icc.mpr hz1_gt.le) hz1_gt.le
    have hWz1_eq : W z1 = h' z1 * hbar z1 := by simp [W, hh_z1]
    have hhb_z1 : 0 < hbar z1 := hbar_pos z1 ⟨hz1_gt, hz1_le⟩
    have hh'_z1 : h' z1 = 0 := by nlinarith
    have hzero := ode_uniqueness_zero hzbar.le hz1_mem hh hh' hode hκ_cont hh_z1 hh'_z1 z_o
      (left_mem_Icc.mpr hzbar.le)
    linarith [hzero.2, h'zo]
  -- Step 2: W ≥ 0 on [z_o, zbar]
  have hW_mono : MonotoneOn W (Icc z_o zbar) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc z_o zbar)
    · exact fun z hz => (hW_deriv z hz).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      exact (hW_deriv z ⟨hz.1.le, hz.2.le⟩).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      have hzab : z ∈ Icc z_o zbar := ⟨hz.1.le, hz.2.le⟩
      rw [(hW_deriv z hzab).deriv]
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hk_sq z hzab)) (hh_pos z ⟨hz.1, hz.2.le⟩).le)
        (hbar_pos z ⟨hz.1, hz.2.le⟩).le
  have hW_nn : ∀ z ∈ Icc z_o zbar, 0 ≤ W z := fun z hz => by
    rw [← hW0]; exact hW_mono (left_mem_Icc.mpr hzbar.le) hz hz.1
  -- Step 3: h / hbar is monotone increasing on (z_o, zbar] with right limit 1 at z_o
  have hratio_ge : ∀ z ∈ Ioc z_o zbar, 1 ≤ h z / hbar z := by
    have hq_mono : MonotoneOn (fun z => h z / hbar z) (Ioc z_o zbar) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioc z_o zbar)
      · intro z hz
        exact ((hh z ⟨hz.1.le, hz.2⟩).continuousAt.div
          (hhbar z ⟨hz.1.le, hz.2⟩).continuousAt (hbar_pos z hz).ne').continuousWithinAt
      · intro z hz
        rw [interior_Ioc] at hz
        have hzab : z ∈ Icc z_o zbar := ⟨hz.1.le, hz.2.le⟩
        exact ((hh z hzab).div (hhbar z hzab) (hbar_pos z ⟨hz.1, hz.2.le⟩).ne').differentiableAt.differentiableWithinAt
      · intro z hz
        rw [interior_Ioc] at hz
        have hzab : z ∈ Icc z_o zbar := ⟨hz.1.le, hz.2.le⟩
        have hd := (hh z hzab).div (hhbar z hzab) (hbar_pos z ⟨hz.1, hz.2.le⟩).ne'
        change 0 ≤ deriv (h / hbar) z
        rw [hd.deriv]
        exact div_nonneg (hW_nn z hzab) (sq_nonneg _)
    have hlim : Tendsto (fun t => h (z_o + t) / hbar (z_o + t)) (𝓝[>] 0) (𝓝 1) := by
      have h1 : Tendsto (fun t => h (z_o + t) / t) (𝓝[>] 0) (𝓝 1) := by
        simpa [slope, hzo, h'zo, div_eq_inv_mul] using
          (hh z_o (left_mem_Icc.mpr hzbar.le)).tendsto_slope_zero_right
      have h2 : Tendsto (fun t => hbar (z_o + t) / t) (𝓝[>] 0) (𝓝 1) := by
        simpa [slope, hbar_zo, hbar'_zo, div_eq_inv_mul] using
          (hhbar z_o (left_mem_Icc.mpr hzbar.le)).tendsto_slope_zero_right
      have hdiv := h1.div h2 one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [Pi.div_apply]
      field_simp [ht.ne']
    intro z hz
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hz.1)] with t ht
    exact hq_mono ⟨by linarith [ht.1], by linarith [ht.2, hz.2]⟩ hz (by linarith [ht.2])
  have hh_ge : ∀ z ∈ Ioc z_o zbar, hbar z ≤ h z ∧ 0 < h z := fun z hz =>
    ⟨(one_le_div (hbar_pos z hz)).mp (hratio_ge z hz), hh_pos z hz⟩
  -- Step 4: h' ≥ hbar' ≥ 0 on [z_o, zbar]
  have hh'_ge : ∀ z ∈ Icc z_o zbar, hbar' z ≤ h' z ∧ 0 ≤ h' z := by
    intro z hz
    by_cases hzz : z = z_o
    · rw [hzz, h'zo, hbar'_zo]; norm_num
    · have hz_ioc : z ∈ Ioc z_o zbar := ⟨lt_of_le_of_ne hz.1 (Ne.symm hzz), hz.2⟩
      have hW_z := hW_nn z hz
      have hhb_pos := hbar_pos z hz_ioc
      have hle_h := (hh_ge z hz_ioc).1
      have hhb'_nn := hbar'_nonneg z hz
      have h1 : hbar' z ≤ h' z := by
        have hmul : hbar' z * hbar z ≤ h' z * hbar z := by
          have : hbar' z * hbar z ≤ h z * hbar' z := by nlinarith
          simp only [W] at hW_z
          linarith
        exact le_of_mul_le_mul_right hmul hhb_pos
      exact ⟨h1, le_trans hhb'_nn h1⟩
  -- Step 5: L^p integral comparison
  refine ⟨hh_ge, hh'_ge, fun p hp => ?_⟩
  have i1 : IntervalIntegrable (fun z => (hbar' z) ^ p) volume z_o zbar := by
    have hc : ContinuousOn (fun z => (hbar' z) ^ p) (Icc z_o zbar) :=
      hhbar'_cont.rpow_const fun _ _ => Or.inr (by linarith)
    exact hc.intervalIntegrable_of_Icc hzbar.le
  have i2 : IntervalIntegrable (fun z => (h' z) ^ p) volume z_o zbar := by
    have hc : ContinuousOn (fun z => (h' z) ^ p) (Icc z_o zbar) :=
      hh'_cont.rpow_const fun _ _ => Or.inr (by linarith)
    exact hc.intervalIntegrable_of_Icc hzbar.le
  exact intervalIntegral.integral_mono_on hzbar.le i1 i2 fun z hz =>
    Real.rpow_le_rpow (hbar'_nonneg z hz) (hh'_ge z hz).1 (by linarith)

/-! ### Helper: Constant-Field Comparison on a Single Turning Interval -/

/-- Forward constant-envelope Sturm comparison on a single turning interval `[z_o, z_star]`. -/
lemma constant_kmax_forward_comparison
    {z_o z_star kmax : ℝ} (hz_star : z_o < z_star) (hkmax : 0 < kmax)
    {κ h h' h'' : ℝ → ℝ}
    (hh : ∀ z ∈ Icc z_o z_star, HasDerivAt h (h' z) z)
    (hh' : ∀ z ∈ Icc z_o z_star, HasDerivAt h' (h'' z) z)
    (hode : ∀ z ∈ Icc z_o z_star, h'' z + (κ z) ^ 2 * h z = 0)
    (hκ_cont : ContinuousOn κ (Icc z_o z_star))
    (hh'_cont : ContinuousOn h' (Icc z_o z_star))
    (hbound : ∀ z ∈ Icc z_o z_star, |κ z| ≤ kmax)
    (hzo : h z_o = 0) (h'zo : h' z_o = 1) (h'zstar : h' z_star = 0) :
    let zbar := z_o + Real.pi / (2 * kmax)
    zbar ≤ z_star ∧
    (∀ z ∈ Icc z_o zbar, 0 ≤ h' z) ∧
    (Real.pi / (4 * kmax) ≤ ∫ z in z_o..zbar, (h' z) ^ 2) ∧
    (2 / (3 * kmax) ≤ ∫ z in z_o..zbar, (h' z) ^ 3) ∧
    (3 * Real.pi / (16 * kmax) ≤ ∫ z in z_o..zbar, (h' z) ^ 4) := by
  dsimp only
  set zbar := z_o + Real.pi / (2 * kmax)
  set hbar := fun z => kmax⁻¹ * Real.sin (kmax * (z - z_o))
  set hbar' := fun z => Real.cos (kmax * (z - z_o))
  set hbar'' := fun z => -(kmax ^ 2 * hbar z)
  have hhb_d : ∀ z : ℝ, HasDerivAt hbar (hbar' z) z := fun z => by
    have hlin : HasDerivAt (fun t => kmax * (t - z_o)) kmax z := by
      simpa using ((hasDerivAt_id z).sub_const z_o).const_mul kmax
    have hsin := (Real.hasDerivAt_sin (kmax * (z - z_o))).comp z hlin
    have hmul := hsin.const_mul kmax⁻¹
    have hval : kmax⁻¹ * (Real.cos (kmax * (z - z_o)) * kmax) = hbar' z := by
      simp only [hbar']; field_simp [hkmax.ne']
    rwa [hval] at hmul
  have hhb'_d : ∀ z : ℝ, HasDerivAt hbar' (hbar'' z) z := fun z => by
    have hlin : HasDerivAt (fun t => kmax * (t - z_o)) kmax z := by
      simpa using ((hasDerivAt_id z).sub_const z_o).const_mul kmax
    have hcos := (Real.hasDerivAt_cos (kmax * (z - z_o))).comp z hlin
    have hval : -Real.sin (kmax * (z - z_o)) * kmax = hbar'' z := by
      simp only [hbar'', hbar]; field_simp [hkmax.ne']
    rwa [hval] at hcos
  -- First prove zbar ≤ z_star by contradiction using law1_sturm_picone_comparison on [z_o, z_star]
  have hzbar_le : zbar ≤ z_star := by
    by_contra hlt
    push Not at hlt
    have hcmp := law1_sturm_picone_comparison hz_star hh hh'
      (fun z _ => hhb_d z) (fun z _ => hhb'_d z) hode (fun z _ => by simp [hbar''])
      hκ_cont continuousOn_const hh'_cont
      ((by fun_prop : Continuous hbar').continuousOn) hbound
      hzo h'zo (by simp [hbar]) (by simp [hbar'])
      (fun z hz => by
        simp only [hbar]
        refine mul_pos (inv_pos.mpr hkmax) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
        · exact mul_pos hkmax (sub_pos.mpr hz.1)
        · have : z - z_o < Real.pi / (2 * kmax) := by linarith [hz.2]
          have := mul_lt_mul_of_pos_left this hkmax
          have hpi2 : kmax * (Real.pi / (2 * kmax)) = Real.pi / 2 := by field_simp [hkmax.ne']
          linarith [Real.pi_pos])
      (fun z hz => by
        simp only [hbar']
        refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
        · have : 0 ≤ kmax * (z - z_o) := mul_nonneg hkmax.le (sub_nonneg.mpr hz.1)
          linarith [Real.pi_pos]
        · have : z - z_o ≤ Real.pi / (2 * kmax) := by linarith [hz.2]
          have := mul_le_mul_of_nonneg_left this hkmax.le
          have hpi2 : kmax * (Real.pi / (2 * kmax)) = Real.pi / 2 := by field_simp [hkmax.ne']
          linarith)
    have hge := (hcmp.2.1 z_star (right_mem_Icc.mpr hz_star.le)).1
    have hpos_cos : 0 < hbar' z_star := by
      simp only [hbar']
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · have : 0 < kmax * (z_star - z_o) := mul_pos hkmax (sub_pos.mpr hz_star)
        linarith [Real.pi_pos]
      · have : z_star - z_o < Real.pi / (2 * kmax) := by linarith
        have := mul_lt_mul_of_pos_left this hkmax
        have hpi2 : kmax * (Real.pi / (2 * kmax)) = Real.pi / 2 := by field_simp [hkmax.ne']
        linarith
    linarith
  have hsub : Icc z_o zbar ⊆ Icc z_o z_star := Icc_subset_Icc_right hzbar_le
  have hzbar_gt : z_o < zbar := by simp only [zbar]; linarith [div_pos Real.pi_pos (mul_pos two_pos hkmax)]
  have hcmp := law1_sturm_picone_comparison hzbar_gt
    (fun z hz => hh z (hsub hz)) (fun z hz => hh' z (hsub hz))
    (fun z _ => hhb_d z) (fun z _ => hhb'_d z)
    (fun z hz => hode z (hsub hz)) (fun z _ => by simp [hbar''])
    (hκ_cont.mono hsub) continuousOn_const (hh'_cont.mono hsub)
    ((by fun_prop : Continuous hbar').continuousOn) (fun z hz => hbound z (hsub hz))
    hzo h'zo (by simp [hbar]) (by simp [hbar'])
    (fun z hz => by
      simp only [hbar]
      refine mul_pos (inv_pos.mpr hkmax) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
      · exact mul_pos hkmax (sub_pos.mpr hz.1)
      · have : z - z_o ≤ Real.pi / (2 * kmax) := by linarith [hz.2]
        have := mul_le_mul_of_nonneg_left this hkmax.le
        have hpi2 : kmax * (Real.pi / (2 * kmax)) = Real.pi / 2 := by field_simp [hkmax.ne']
        linarith [Real.pi_pos])
    (fun z hz => by
      simp only [hbar']
      refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
      · have : 0 ≤ kmax * (z - z_o) := mul_nonneg hkmax.le (sub_nonneg.mpr hz.1)
        linarith [Real.pi_pos]
      · have : z - z_o ≤ Real.pi / (2 * kmax) := by linarith [hz.2]
        have := mul_le_mul_of_nonneg_left this hkmax.le
        have hpi2 : kmax * (Real.pi / (2 * kmax)) = Real.pi / 2 := by field_simp [hkmax.ne']
        linarith)
  have hsubst : ∀ n : ℕ, 1 ≤ n →
      ∫ z in z_o..zbar, (hbar' z) ^ n = kmax⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ) ^ n := by
    intro n _
    have hcomp := intervalIntegral.integral_comp_mul_sub (f := fun θ => (Real.cos θ) ^ n)
      (a := z_o) (b := zbar) hkmax.ne' z_o
    -- ∫ z in z_o..zbar, (cos (kmax * z - z_o)) ... wait: use comp_mul_left + sub_right!
    have hcomp1 := intervalIntegral.integral_comp_sub_right (f := fun t => (Real.cos (kmax * t)) ^ n)
      z_o (a := z_o) (b := zbar)
    have hcomp2 := intervalIntegral.integral_comp_mul_left (f := fun θ => (Real.cos θ) ^ n)
      hkmax.ne' (a := (0 : ℝ)) (b := Real.pi / (2 * kmax))
    have hzb : zbar - z_o = Real.pi / (2 * kmax) := by simp [zbar]
    have hkm : kmax * (Real.pi / (2 * kmax)) = Real.pi / 2 := by field_simp [hkmax.ne']
    rw [sub_self, hzb] at hcomp1
    rw [mul_zero, hkm, smul_eq_mul] at hcomp2
    exact hcomp1.trans hcomp2
  refine ⟨hzbar_le, fun z hz => (hcmp.2.1 z hz).2, ?_, ?_, ?_⟩
  · have h2 := hcmp.2.2 2 (by norm_num)
    simp only [Real.rpow_two] at h2
    rw [hsubst 2 (by norm_num), integral_cos_sq_half_pi] at h2
    refine le_trans (le_of_eq ?_) h2; field_simp [hkmax.ne']
  · have h3 := hcmp.2.2 3 (by norm_num)
    simp only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h3
    rw [hsubst 3 (by norm_num), integral_cos_cube_half_pi] at h3
    refine le_trans (le_of_eq ?_) h3; field_simp [hkmax.ne']
  · have h4 := hcmp.2.2 4 (by norm_num)
    simp only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h4
    rw [hsubst 4 (by norm_num), integral_cos_fourth_half_pi] at h4
    refine le_trans (le_of_eq ?_) h4; field_simp [hkmax.ne']

/-! ### Helper: Algebraic Optimization of the One-Parameter Pareto Envelope -/

private lemma pareto_envelope_algebra
    {kmax M_inv Cc Cs : ℝ} (hkmax : 0 < kmax) (hMinv : 0 ≤ M_inv)
    (hCc_floor : Real.pi / (4 * kmax) * (1 + M_inv ^ 2) ≤ Cc)
    (henv : ∀ b : ℝ, (1 - Real.sqrt 5) / 4 ≤ b → b ≤ (1 + Real.sqrt 5) / 4 →
      (1 / 2 + b - 2 * b ^ 2) * (Real.pi / (16 * kmax)) * (1 + M_inv ^ 4) +
      (1 / 2 + b) * (1 / (9 * kmax ^ 2 * Cc)) * (1 + M_inv ^ 3) ^ 2 ≤ Cs) :
    (5 * Real.pi / (128 * kmax) * (1 + M_inv ^ 4) ≤ Cs) ∧
    (bStar M_inv kmax Cc ≤ 1 / 4 + 16 / (9 * Real.pi ^ 2) ∧
      bStar M_inv kmax Cc < (1 + Real.sqrt 5) / 4) ∧
    (5 * Real.pi / (128 * kmax) * (1 + M_inv ^ 4) +
      (1 + M_inv ^ 3) ^ 2 / (12 * kmax ^ 2 * Cc) +
      2 * (1 + M_inv ^ 3) ^ 4 / (81 * Real.pi * (1 + M_inv ^ 4) * kmax ^ 3 * Cc ^ 2) ≤ Cs) ∧
    ((3 + Real.sqrt 5) / (36 * kmax ^ 2) * (1 + M_inv ^ 3) ^ 2 ≤ Cs * Cc) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1m2 : 0 < 1 + M_inv ^ 2 := by positivity
  have h1m4 : 0 < 1 + M_inv ^ 4 := by positivity
  have hCc_pos : 0 < Cc := lt_of_lt_of_le (by positivity) hCc_floor
  have hs5_lo : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hCs_floor : 5 * Real.pi / (128 * kmax) * (1 + M_inv ^ 4) ≤ Cs := by
    have h14 := henv (1 / 4) (by linarith) (by linarith)
    have hnn : 0 ≤ (1 / 2 + (1 / 4 : ℝ)) * (1 / (9 * kmax ^ 2 * Cc)) * (1 + M_inv ^ 3) ^ 2 := by
      positivity
    have hval : (1 / 2 + (1 / 4 : ℝ) - 2 * (1 / 4 : ℝ) ^ 2) * (Real.pi / (16 * kmax)) *
        (1 + M_inv ^ 4) = 5 * Real.pi / (128 * kmax) * (1 + M_inv ^ 4) := by ring
    linarith
  have hbStar_bound : bStar M_inv kmax Cc ≤ 1 / 4 + 16 / (9 * Real.pi ^ 2) ∧
      bStar M_inv kmax Cc < (1 + Real.sqrt 5) / 4 := by
    unfold bStar
    have hM_id : (1 + M_inv ^ 3) ^ 2 ≤ (1 + M_inv ^ 4) * (1 + M_inv ^ 2) := by
      nlinarith [sq_nonneg (M_inv * (1 - M_inv))]
    have hkCc : Real.pi / 4 * (1 + M_inv ^ 2) ≤ kmax * Cc := by
      have hm := mul_le_mul_of_nonneg_left hCc_floor hkmax.le
      have hrew : kmax * (Real.pi / (4 * kmax) * (1 + M_inv ^ 2)) = Real.pi / 4 * (1 + M_inv ^ 2) := by
        field_simp [hkmax.ne']
      linarith
    have hle1 : 4 * (1 + M_inv ^ 3) ^ 2 / (9 * Real.pi * (1 + M_inv ^ 4) * kmax * Cc) ≤
        16 / (9 * Real.pi ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul : (1 + M_inv ^ 3) ^ 2 * Real.pi ≤ (1 + M_inv ^ 4) * (4 * (kmax * Cc)) := by
        have h1 : (1 + M_inv ^ 3) ^ 2 * Real.pi ≤ (1 + M_inv ^ 4) * ((1 + M_inv ^ 2) * Real.pi) := by
          have := mul_le_mul_of_nonneg_right hM_id hpi.le; linarith
        have h2 : (1 + M_inv ^ 2) * Real.pi ≤ 4 * (kmax * Cc) := by linarith
        have h3 := mul_le_mul_of_nonneg_left h2 h1m4.le
        linarith
      nlinarith [hpi]
    have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hpi2_gt : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    have h16_lt : 16 / (9 * Real.pi ^ 2) < 16 / (9 * (3.1415 : ℝ) ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hnum : (1 / 4 : ℝ) + 16 / (9 * (3.1415 : ℝ) ^ 2) < (1 + 2.236) / 4 := by norm_num
    exact ⟨by linarith, by linarith⟩
  have h3term : 5 * Real.pi / (128 * kmax) * (1 + M_inv ^ 4) +
      (1 + M_inv ^ 3) ^ 2 / (12 * kmax ^ 2 * Cc) +
      2 * (1 + M_inv ^ 3) ^ 4 / (81 * Real.pi * (1 + M_inv ^ 4) * kmax ^ 3 * Cc ^ 2) ≤ Cs := by
    have hb_ge : (1 - Real.sqrt 5) / 4 ≤ bStar M_inv kmax Cc := by
      unfold bStar
      have hterm : 0 ≤ 4 * (1 + M_inv ^ 3) ^ 2 / (9 * Real.pi * (1 + M_inv ^ 4) * kmax * Cc) := by
        positivity
      linarith
    have hinst := henv (bStar M_inv kmax Cc) hb_ge hbStar_bound.2.le
    refine le_trans (le_of_eq ?_) hinst
    unfold bStar
    field_simp [hpi.ne', hkmax.ne', hCc_pos.ne', h1m4.ne']
    ring
  have hprod : (3 + Real.sqrt 5) / (36 * kmax ^ 2) * (1 + M_inv ^ 3) ^ 2 ≤ Cs * Cc := by
    have hinst := henv ((1 + Real.sqrt 5) / 4) (by linarith) le_rfl
    have hq0 : 1 / 2 + (1 + Real.sqrt 5) / 4 - 2 * ((1 + Real.sqrt 5) / 4) ^ 2 = 0 := by
      nlinarith [hs5_sq]
    rw [hq0, zero_mul, zero_mul, zero_add] at hinst
    have hmul := mul_le_mul_of_nonneg_right hinst hCc_pos.le
    refine le_trans (le_of_eq ?_) hmul
    field_simp [hkmax.ne', hCc_pos.ne']
    ring
  exact ⟨hCs_floor, hbStar_bound, h3term, hprod⟩

/-! ### Part (iii): Universal Scherzer Floors and Coupled Pareto Envelope -/

/-- Universal `C_c` floor for any `C⁰` wavenumber `κ` with `|κ| ≤ kmax` and finite real image. -/
theorem law1_Cc_floor_finite_image_c0
    {z_o z_i kmax : ℝ} (hzi : z_o < z_i) (hkmax : 0 < kmax)
    {κ h h' h'' : ℝ → ℝ}
    (hh : ∀ z ∈ Icc z_o z_i, HasDerivAt h (h' z) z)
    (hh' : ∀ z ∈ Icc z_o z_i, HasDerivAt h' (h'' z) z)
    (hode : ∀ z ∈ Icc z_o z_i, h'' z + (κ z) ^ 2 * h z = 0)
    (hκ_cont : ContinuousOn κ (Icc z_o z_i))
    (hh'_cont : ContinuousOn h' (Icc z_o z_i))
    (hbound : ∀ z ∈ Icc z_o z_i, |κ z| ≤ kmax)
    (hzo : h z_o = 0) (h'zo : h' z_o = 1) (hzi0 : h z_i = 0) :
    Real.pi / (4 * kmax) * (1 + |h' z_i| ^ 2) ≤ CcRound κ h z_o z_i := by
  have hh_cont : ContinuousOn h (Icc z_o z_i) := fun z hz => (hh z hz).continuousAt.continuousWithinAt
  have h'zi_ne : h' z_i ≠ 0 := by
    intro h0
    have hzero := ode_uniqueness_zero hzi.le (right_mem_Icc.mpr hzi.le) hh hh' hode hκ_cont
      hzi0 h0 z_o (left_mem_Icc.mpr hzi.le)
    linarith [hzero.2, h'zo]
  set Z := {z ∈ Icc z_o z_i | h' z = 0}
  have hZ_ne : Z.Nonempty := by
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_zero hzi hh_cont (by rw [hzo, hzi0])
      (fun z hz => hh z ⟨hz.1.le, hz.2.le⟩)
    exact ⟨c, ⟨hc.1.le, hc.2.le⟩, hcd⟩
  have hZ_closed : IsClosed Z := by
    have h1 : Z = Icc z_o z_i ∩ h' ⁻¹' {0} := rfl
    rw [h1]
    exact hh'_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hZ_compact : IsCompact Z := isCompact_Icc.of_isClosed_subset hZ_closed (fun _ hz => hz.1)
  obtain ⟨z_star, hz_star_mem, hz_star_min⟩ := hZ_compact.exists_isMinOn hZ_ne continuousOn_id
  obtain ⟨z_star_b, hz_star_b_mem, hz_star_b_max⟩ := hZ_compact.exists_isMaxOn hZ_ne continuousOn_id
  have hz_star_gt : z_o < z_star := lt_of_le_of_ne hz_star_mem.1.1 (fun heq => by
    have : h' z_o = 0 := by rw [heq]; exact hz_star_mem.2
    linarith)
  have hz_star_b_lt : z_star_b < z_i := lt_of_le_of_ne hz_star_b_mem.1.2 (fun heq => by
    exact h'zi_ne (by rw [← heq]; exact hz_star_b_mem.2))
  have hz_disj : z_star ≤ z_star_b := hz_star_min hz_star_b_mem
  have hsub_f : Icc z_o z_star ⊆ Icc z_o z_i := Icc_subset_Icc_right hz_star_mem.1.2
  have hfwd := constant_kmax_forward_comparison hz_star_gt hkmax
    (fun z hz => hh z (hsub_f hz)) (fun z hz => hh' z (hsub_f hz))
    (fun z hz => hode z (hsub_f hz)) (hκ_cont.mono hsub_f) (hh'_cont.mono hsub_f)
    (fun z hz => hbound z (hsub_f hz)) hzo h'zo hz_star_mem.2
  set Minv := |h' z_i|
  have hMinv_pos : 0 < Minv := abs_pos.mpr h'zi_ne
  set sg : ℝ := if 0 < h' z_i then 1 else -1
  have hsg_sq : sg ^ 2 = 1 := by simp only [sg]; split_ifs <;> norm_num
  have hsg_mul : sg * h' z_i = Minv := by
    simp only [sg, Minv]
    split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · push Not at h
      rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne h h'zi_ne)]
  set hb := fun s => -(sg / Minv) * h (z_i - s)
  set hb' := fun s => (sg / Minv) * h' (z_i - s)
  set hb'' := fun s => -(sg / Minv) * h'' (z_i - s)
  set L_b := z_i - z_star_b
  have hLb_pos : 0 < L_b := sub_pos.mpr hz_star_b_lt
  have hback_map : ∀ s ∈ Icc 0 L_b, z_i - s ∈ Icc z_o z_i := fun s hs =>
    ⟨by linarith [hs.2, hz_star_b_mem.1.1], by linarith [hs.1]⟩
  have hhb_d : ∀ s ∈ Icc 0 L_b, HasDerivAt hb (hb' s) s := fun s hs => by
    have hsub_d : HasDerivAt (fun t : ℝ => z_i - t) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub z_i
    have h1 := ((hh (z_i - s) (hback_map s hs)).comp s hsub_d).const_mul (-(sg / Minv))
    have hval : -(sg / Minv) * (h' (z_i - s) * -1) = hb' s := by simp only [hb']; ring
    rwa [hval] at h1
  have hhb'_d : ∀ s ∈ Icc 0 L_b, HasDerivAt hb' (hb'' s) s := fun s hs => by
    have hsub_d : HasDerivAt (fun t : ℝ => z_i - t) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub z_i
    have h1 := ((hh' (z_i - s) (hback_map s hs)).comp s hsub_d).const_mul (sg / Minv)
    have hval : sg / Minv * (h'' (z_i - s) * -1) = hb'' s := by simp only [hb'']; ring
    rwa [hval] at h1
  have hbwd := constant_kmax_forward_comparison hLb_pos hkmax (κ := fun s => κ (z_i - s)) hhb_d hhb'_d
    (fun s hs => by
      simp only [hb'', hb]
      have ho := hode (z_i - s) (hback_map s hs)
      linear_combination -(sg / Minv) * ho)
    (hκ_cont.comp ((by fun_prop : Continuous fun t : ℝ => z_i - t).continuousOn) hback_map)
    ((hh'_cont.comp ((by fun_prop : Continuous fun t : ℝ => z_i - t).continuousOn) hback_map).const_mul _)
    (fun s hs => hbound (z_i - s) (hback_map s hs))
    (by simp [hb, hzi0])
    (by simp only [hb', sub_zero]; rw [div_mul_eq_mul_div, hsg_mul, div_self hMinv_pos.ne'])
    (by simp [hb', L_b, hz_star_b_mem.2])
  set zbar_f := z_o + Real.pi / (2 * kmax)
  set zbar_b := z_i - Real.pi / (2 * kmax)
  have hzb_ge : z_star_b ≤ zbar_b := by
    have := hbwd.1; simp only [L_b, zero_add] at this; linarith
  have hCc_eq := law1_Cc_eq_integral_h'_sq hzi hh hh' hode hκ_cont hh'_cont hzo hzi0
  have hbwd_int2 : Real.pi / (4 * kmax) * Minv ^ 2 ≤ ∫ z in zbar_b..z_i, (h' z) ^ 2 := by
    have hsub_int : ∫ s in (0 : ℝ)..(Real.pi / (2 * kmax)), (hb' s) ^ 2 =
        (1 / Minv ^ 2) * ∫ z in zbar_b..z_i, (h' z) ^ 2 := by
      have heq : (fun s => (hb' s) ^ 2) = fun s => (1 / Minv ^ 2) * (h' (z_i - s)) ^ 2 := by
        funext s; simp only [hb']; rw [mul_pow, div_pow, hsg_sq]
      rw [heq, intervalIntegral.integral_const_mul]
      congr 1
      have := intervalIntegral.integral_comp_sub_left (fun t => (h' t) ^ 2) z_i
        (a := (0 : ℝ)) (b := Real.pi / (2 * kmax))
      simpa [zbar_b] using this
    have hge := hbwd.2.2.1
    rw [zero_add, hsub_int] at hge
    have hm := mul_le_mul_of_nonneg_right hge (sq_nonneg Minv)
    have hcancel : (1 / Minv ^ 2) * (∫ z in zbar_b..z_i, (h' z) ^ 2) * Minv ^ 2 =
        ∫ z in zbar_b..z_i, (h' z) ^ 2 := by field_simp [hMinv_pos.ne']
    linarith
  rw [hCc_eq]
  have h1 : z_o ≤ zbar_f := by linarith [div_pos Real.pi_pos (mul_pos two_pos hkmax)]
  have h2 : zbar_f ≤ zbar_b := le_trans hfwd.1 (le_trans hz_disj hzb_ge)
  have h3 : zbar_b ≤ z_i := by linarith [div_pos Real.pi_pos (mul_pos two_pos hkmax)]
  have hfc := hh'_cont.pow 2
  have i1 : IntervalIntegrable (fun z => (h' z) ^ 2) volume z_o zbar_f :=
    (hfc.mono (Icc_subset_Icc_right (le_trans h2 h3))).intervalIntegrable_of_Icc h1
  have i2 : IntervalIntegrable (fun z => (h' z) ^ 2) volume zbar_f zbar_b :=
    (hfc.mono (Icc_subset_Icc h1 h3)).intervalIntegrable_of_Icc h2
  have i3 : IntervalIntegrable (fun z => (h' z) ^ 2) volume zbar_b z_i :=
    (hfc.mono (Icc_subset_Icc_left (le_trans h1 h2))).intervalIntegrable_of_Icc h3
  have hmid : 0 ≤ ∫ z in zbar_f..zbar_b, (h' z) ^ 2 :=
    intervalIntegral.integral_nonneg h2 fun _ _ => sq_nonneg _
  have ha1 := intervalIntegral.integral_add_adjacent_intervals i1 i2
  have ha2 := intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3
  have hfwd1 : Real.pi / (4 * kmax) ≤ ∫ z in z_o..zbar_f, (h' z) ^ 2 := hfwd.2.2.1
  linarith [hfwd1, hbwd_int2, hmid, ha1, ha2]

/-- Theorem 3.1(iii), finite real imaging (Eqs. `eq:univ_Cc`–`eq:pareto_product`). -/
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
    ((3 + Real.sqrt 5) / (36 * kmax ^ 2) * (1 + M_inv ^ 3) ^ 2 ≤ Cs * Cc) := by
  dsimp only
  have hh_cont : ContinuousOn h (Icc z_o z_i) := fun z hz => (hh z hz).continuousAt.continuousWithinAt
  have hκ_cont : ContinuousOn κ (Icc z_o z_i) := fun z hz => (hκ z hz).continuousAt.continuousWithinAt
  -- By Rolle's theorem, Z = {z ∈ Icc z_o z_i | h' z = 0} is nonempty and compact, disjoint from {z_o, z_i}
  set Z := {z ∈ Icc z_o z_i | h' z = 0}
  have hZ_ne : Z.Nonempty := by
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_zero hzi hh_cont (by rw [hzo, hzi0])
      (fun z hz => hh z ⟨hz.1.le, hz.2.le⟩)
    exact ⟨c, ⟨hc.1.le, hc.2.le⟩, hcd⟩
  have hZ_closed : IsClosed Z := by
    have : Z = Icc z_o z_i ∩ h' ⁻¹' {0} := rfl
    rw [this]
    exact hh'_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hZ_compact : IsCompact Z := isCompact_Icc.of_isClosed_subset hZ_closed fun _ hz => hz.1
  obtain ⟨z_star, hz_star_mem, hz_star_min⟩ := hZ_compact.exists_isMinOn hZ_ne continuousOn_id
  obtain ⟨z_star_b, hz_star_b_mem, hz_star_b_max⟩ := hZ_compact.exists_isMaxOn hZ_ne continuousOn_id
  have hz_star_gt : z_o < z_star := lt_of_le_of_ne hz_star_mem.1.1 (fun heq => by
    have := hz_star_mem.2; rw [← heq, h'zo] at this; norm_num at this)
  have hz_star_b_lt : z_star_b < z_i := lt_of_le_of_ne hz_star_b_mem.1.2 (fun heq => by
    exact h'zi_ne (by rw [← heq]; exact hz_star_b_mem.2))
  have hz_disj : z_star ≤ z_star_b := hz_star_min hz_star_b_mem
  -- Forward comparison on [z_o, z_star]
  have hsub_f : Icc z_o z_star ⊆ Icc z_o z_i := Icc_subset_Icc_right hz_star_mem.1.2
  have hfwd := constant_kmax_forward_comparison hz_star_gt hkmax
    (fun z hz => hh z (hsub_f hz)) (fun z hz => hh' z (hsub_f hz))
    (fun z hz => hode z (hsub_f hz)) (hκ_cont.mono hsub_f) (hh'_cont.mono hsub_f)
    (fun z hz => hbound z (hsub_f hz)) hzo h'zo hz_star_mem.2
  -- Backward comparison on [0, z_i - z_star_b] via h_b(s) = -sgn(h'(z_i)) / |h'(z_i)| * h(z_i - s)
  set Minv := |h' z_i|
  have hMinv_pos : 0 < Minv := abs_pos.mpr h'zi_ne
  set sg : ℝ := if 0 < h' z_i then 1 else -1
  have hsg_sq : sg ^ 2 = 1 := by simp only [sg]; split_ifs <;> norm_num
  have hsg_mul : sg * h' z_i = Minv := by
    simp only [sg, Minv]
    split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · push Not at h
      rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne h h'zi_ne)]
  set hb := fun s => -(sg / Minv) * h (z_i - s)
  set hb' := fun s => (sg / Minv) * h' (z_i - s)
  set hb'' := fun s => -(sg / Minv) * h'' (z_i - s)
  set κb := fun s => κ (z_i - s)
  set L_b := z_i - z_star_b
  have hLb_pos : 0 < L_b := sub_pos.mpr hz_star_b_lt
  have hback_map : ∀ s ∈ Icc 0 L_b, z_i - s ∈ Icc z_o z_i := fun s hs =>
    ⟨by linarith [hs.2, hz_star_b_mem.1.1], by linarith [hs.1]⟩
  have hhb_d : ∀ s ∈ Icc 0 L_b, HasDerivAt hb (hb' s) s := fun s hs => by
    have hsub_d : HasDerivAt (fun t : ℝ => z_i - t) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub z_i
    have h1 := ((hh (z_i - s) (hback_map s hs)).comp s hsub_d).const_mul (-(sg / Minv))
    have hval : -(sg / Minv) * (h' (z_i - s) * -1) = hb' s := by simp only [hb']; ring
    rwa [hval] at h1
  have hhb'_d : ∀ s ∈ Icc 0 L_b, HasDerivAt hb' (hb'' s) s := fun s hs => by
    have hsub_d : HasDerivAt (fun t : ℝ => z_i - t) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub z_i
    have h1 := ((hh' (z_i - s) (hback_map s hs)).comp s hsub_d).const_mul (sg / Minv)
    have hval : sg / Minv * (h'' (z_i - s) * -1) = hb'' s := by simp only [hb'']; ring
    rwa [hval] at h1
  have hbwd := constant_kmax_forward_comparison hLb_pos hkmax (κ := κb) hhb_d hhb'_d
    (fun s hs => by
      simp only [hb'', hb, κb]
      have ho := hode (z_i - s) (hback_map s hs)
      linear_combination -(sg / Minv) * ho)
    (hκ_cont.comp ((by fun_prop : Continuous fun t : ℝ => z_i - t).continuousOn) hback_map)
    ((hh'_cont.comp ((by fun_prop : Continuous fun t : ℝ => z_i - t).continuousOn) hback_map).const_mul _)
    (fun s hs => hbound (z_i - s) (hback_map s hs))
    (by simp [hb, hzi0])
    (by simp only [hb', sub_zero]; rw [div_mul_eq_mul_div, hsg_mul, div_self hMinv_pos.ne'])
    (by simp [hb', L_b, hz_star_b_mem.2])
  -- Translate forward and backward bounds back to [z_o, z_star] and [z_star_b, z_i]
  set zbar_f := z_o + Real.pi / (2 * kmax)
  set zbar_b := z_i - Real.pi / (2 * kmax)
  have hzb_ge : z_star_b ≤ zbar_b := by
    have := hbwd.1; simp only [L_b, zero_add] at this; linarith
  have hCc_eq := law1_Cc_eq_integral_h'_sq hzi hh hh' hode hκ_cont hh'_cont hzo hzi0
  -- Helper: split integral on [z_o, z_i] into [z_o, z_star] + [z_star_b, z_i] for nonneg f
  have hsplit_nn : ∀ (f : ℝ → ℝ), ContinuousOn f (Icc z_o z_i) → (∀ z ∈ Icc z_o z_i, 0 ≤ f z) →
      (∫ z in z_o..zbar_f, f z) + (∫ z in zbar_b..z_i, f z) ≤ ∫ z in z_o..z_i, f z := by
    intro f hfc hfnn
    have h1 : z_o ≤ zbar_f := by linarith [div_pos Real.pi_pos (mul_pos two_pos hkmax)]
    have h2 : zbar_f ≤ zbar_b := le_trans hfwd.1 (le_trans hz_disj hzb_ge)
    have h3 : zbar_b ≤ z_i := by linarith [div_pos Real.pi_pos (mul_pos two_pos hkmax)]
    have i1 : IntervalIntegrable f volume z_o zbar_f :=
      (hfc.mono (Icc_subset_Icc_right (le_trans h2 h3))).intervalIntegrable_of_Icc h1
    have i2 : IntervalIntegrable f volume zbar_f zbar_b :=
      (hfc.mono (Icc_subset_Icc h1 h3)).intervalIntegrable_of_Icc h2
    have i3 : IntervalIntegrable f volume zbar_b z_i :=
      (hfc.mono (Icc_subset_Icc_left (le_trans h1 h2))).intervalIntegrable_of_Icc h3
    have hmid : 0 ≤ ∫ z in zbar_f..zbar_b, f z :=
      intervalIntegral.integral_nonneg h2 fun z hz => hfnn z ⟨le_trans h1 hz.1, le_trans hz.2 h3⟩
    have ha1 := intervalIntegral.integral_add_adjacent_intervals i1 i2
    have ha2 := intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3
    linarith
  -- Backward substitution helper for ∫_{zbar_b}^{z_i} (h')^p
  have hbwd_int2 : Real.pi / (4 * kmax) * Minv ^ 2 ≤ ∫ z in zbar_b..z_i, (h' z) ^ 2 := by
    have hsub_int : ∫ s in (0 : ℝ)..(Real.pi / (2 * kmax)), (hb' s) ^ 2 =
        (1 / Minv ^ 2) * ∫ z in zbar_b..z_i, (h' z) ^ 2 := by
      have heq : (fun s => (hb' s) ^ 2) = fun s => (1 / Minv ^ 2) * (h' (z_i - s)) ^ 2 := by
        funext s; simp only [hb']; rw [mul_pow, div_pow, hsg_sq]
      rw [heq, intervalIntegral.integral_const_mul]
      congr 1
      have := intervalIntegral.integral_comp_sub_left (fun t => (h' t) ^ 2) z_i
        (a := (0 : ℝ)) (b := Real.pi / (2 * kmax))
      simpa [zbar_b] using this
    have hge := hbwd.2.2.1
    rw [zero_add, hsub_int] at hge
    have hm := mul_le_mul_of_nonneg_right hge (sq_nonneg Minv)
    have hcancel : (1 / Minv ^ 2) * (∫ z in zbar_b..z_i, (h' z) ^ 2) * Minv ^ 2 =
        ∫ z in zbar_b..z_i, (h' z) ^ 2 := by field_simp [hMinv_pos.ne']
    linarith
  have hbwd_int4 : 3 * Real.pi / (16 * kmax) * Minv ^ 4 ≤ ∫ z in zbar_b..z_i, (h' z) ^ 4 := by
    have hsub_int : ∫ s in (0 : ℝ)..(Real.pi / (2 * kmax)), (hb' s) ^ 4 =
        (1 / Minv ^ 4) * ∫ z in zbar_b..z_i, (h' z) ^ 4 := by
      have heq : (fun s => (hb' s) ^ 4) = fun s => (1 / Minv ^ 4) * (h' (z_i - s)) ^ 4 := by
        funext s; simp only [hb']
        rw [mul_pow, div_pow, show sg ^ 4 = (sg ^ 2) ^ 2 by ring, hsg_sq]; ring
      rw [heq, intervalIntegral.integral_const_mul]
      congr 1
      have := intervalIntegral.integral_comp_sub_left (fun t => (h' t) ^ 4) z_i
        (a := (0 : ℝ)) (b := Real.pi / (2 * kmax))
      simpa [zbar_b] using this
    have hge := hbwd.2.2.2.2
    rw [zero_add, hsub_int] at hge
    have hm := mul_le_mul_of_nonneg_right hge (pow_nonneg hMinv_pos.le 4)
    have hcancel : (1 / Minv ^ 4) * (∫ z in zbar_b..z_i, (h' z) ^ 4) * Minv ^ 4 =
        ∫ z in zbar_b..z_i, (h' z) ^ 4 := by field_simp [hMinv_pos.ne']
    linarith
  -- Universal C_c floor!
  have hCc_floor : Real.pi / (4 * kmax) * (1 + Minv ^ 2) ≤ CcRound κ h z_o z_i := by
    rw [hCc_eq]
    have hsp := hsplit_nn (fun z => (h' z) ^ 2) (hh'_cont.pow 2) (fun _ _ => sq_nonneg _)
    linarith [hfwd.2.2.1, hbwd_int2]
  -- Fourth-power integral floor!
  have h4_floor : 3 * Real.pi / (16 * kmax) * (1 + Minv ^ 4) ≤ ∫ z in z_o..z_i, (h' z) ^ 4 := by
    have hsp := hsplit_nn (fun z => (h' z) ^ 4) (hh'_cont.pow 4) (fun _ _ => by positivity)
    linarith [hfwd.2.2.2.2, hbwd_int4]
  -- Third-power + κ⁴ h⁴ floor combining forward [z_o, z_star] and backward [z_star_b, z_i]!
  have hCc_pos : 0 < CcRound κ h z_o z_i := lt_of_lt_of_le (by positivity) hCc_floor
  have hκ4_floor : (1 / (9 * kmax ^ 2 * CcRound κ h z_o z_i)) * (1 + Minv ^ 3) ^ 2 ≤
      ∫ z in z_o..z_i, (κ z) ^ 4 * (h z) ^ 4 := by
    -- Forward: (1/2) ∫_{z_o}^{z_star} (h')^3 = ∫_{z_o}^{z_star} κ^2 h^2 h' ≤ ∫_{z_o}^{z_star} κ^2 h^2 |h'|
    -- Note on [z_o, z_star], h' ≥ 0 (since h'(z_o) = 1 > 0 and z_star is the FIRST zero of h'!)
    have hf_nn : ∀ z ∈ Icc z_o z_star, 0 ≤ h' z := by
      intro z hz
      by_contra hlt
      push Not at hlt
      have hne : z ≠ z_star := fun h => by rw [h, hz_star_mem.2] at hlt; linarith
      have hlt_zs : z < z_star := lt_of_le_of_ne hz.2 hne
      have h0_mem : (0 : ℝ) ∈ Icc (h' z) (h' z_o) := ⟨hlt.le, by rw [h'zo]; norm_num⟩
      obtain ⟨c, hc, hcd⟩ := intermediate_value_Icc' hz.1
        (hh'_cont.mono (Icc_subset_Icc_right (le_trans hz.2 hz_star_mem.1.2))) h0_mem
      have hcZ : c ∈ Z := ⟨⟨hc.1, le_trans hc.2 (le_trans hz.2 hz_star_mem.1.2)⟩, hcd⟩
      have hmin : z_star ≤ c := hz_star_min hcZ
      linarith [hmin, hc.2, hlt_zs]
    have hb_sign : ∀ z ∈ Icc z_star_b z_i, 0 ≤ sg * h' z := by
      intro z hz
      by_contra hlt
      push Not at hlt
      have hne : z ≠ z_star_b := fun h => by rw [h, hz_star_b_mem.2, mul_zero] at hlt; linarith
      have hgt_zb : z_star_b < z := lt_of_le_of_ne hz.1 (Ne.symm hne)
      have h0_mem : (0 : ℝ) ∈ Icc (sg * h' z) (sg * h' z_i) := ⟨hlt.le, by rw [hsg_mul]; exact hMinv_pos.le⟩
      obtain ⟨c, hc, hcd⟩ := intermediate_value_Icc hz.2
        ((hh'_cont.mono (Icc_subset_Icc_left (le_trans hz_star_b_mem.1.1 hz.1))).const_mul sg) h0_mem
      have hcd0 : h' c = 0 := by
        have : sg ≠ 0 := by intro hs; rw [hs] at hsg_sq; norm_num at hsg_sq
        exact (mul_eq_zero.mp hcd).resolve_left this
      have hcZ : c ∈ Z := ⟨⟨le_trans hz_star_b_mem.1.1 (le_trans hz.1 hc.1), hc.2⟩, hcd0⟩
      have hmax : c ≤ z_star_b := hz_star_b_max hcZ
      linarith [hmax, hc.1, hgt_zb]
    have hfwd3 : 2 / (3 * kmax) ≤ ∫ z in z_o..z_star, (h' z) ^ 3 := by
      have i1 : IntervalIntegrable (fun z => (h' z) ^ 3) volume z_o zbar_f :=
        ((hh'_cont.mono (Icc_subset_Icc_right (le_trans hfwd.1 hz_star_mem.1.2))).pow 3).intervalIntegrable_of_Icc
          (by linarith [div_pos Real.pi_pos (mul_pos two_pos hkmax)])
      have i2 : IntervalIntegrable (fun z => (h' z) ^ 3) volume zbar_f z_star :=
        ((hh'_cont.mono (Icc_subset_Icc (by linarith [div_pos Real.pi_pos (mul_pos two_pos hkmax)]) hz_star_mem.1.2)).pow 3).intervalIntegrable_of_Icc hfwd.1
      have hnn : 0 ≤ ∫ z in zbar_f..z_star, (h' z) ^ 3 :=
        intervalIntegral.integral_nonneg hfwd.1 fun z hz =>
          pow_nonneg (hf_nn z ⟨by linarith [div_pos Real.pi_pos (mul_pos two_pos hkmax), hz.1], hz.2⟩) 3
      linarith [intervalIntegral.integral_add_adjacent_intervals i1 i2, hfwd.2.2.2.1]
    have hbwd3 : 2 / (3 * kmax) * Minv ^ 3 ≤ ∫ z in z_star_b..z_i, (sg * h' z) ^ 3 := by
      have hsub_int : ∫ s in (0 : ℝ)..(Real.pi / (2 * kmax)), (hb' s) ^ 3 =
          (1 / Minv ^ 3) * ∫ z in zbar_b..z_i, (sg * h' z) ^ 3 := by
        have heq : (fun s => (hb' s) ^ 3) = fun s => (1 / Minv ^ 3) * (sg * h' (z_i - s)) ^ 3 := by
          funext s; simp only [hb']; ring
        rw [heq, intervalIntegral.integral_const_mul]
        congr 1
        have := intervalIntegral.integral_comp_sub_left (fun t => (sg * h' t) ^ 3) z_i
          (a := (0 : ℝ)) (b := Real.pi / (2 * kmax))
        simpa [zbar_b] using this
      have hge1 : 2 / (3 * kmax) * Minv ^ 3 ≤ ∫ z in zbar_b..z_i, (sg * h' z) ^ 3 := by
        have hge := hbwd.2.2.2.1
        rw [zero_add, hsub_int] at hge
        have hm := mul_le_mul_of_nonneg_right hge (pow_nonneg hMinv_pos.le 3)
        have hcancel : (1 / Minv ^ 3) * (∫ z in zbar_b..z_i, (sg * h' z) ^ 3) * Minv ^ 3 =
            ∫ z in zbar_b..z_i, (sg * h' z) ^ 3 := by field_simp [hMinv_pos.ne']
        linarith
      have i1 : IntervalIntegrable (fun z => (sg * h' z) ^ 3) volume z_star_b zbar_b :=
        (((hh'_cont.mono (Icc_subset_Icc hz_star_b_mem.1.1 (by linarith [div_pos Real.pi_pos (mul_pos two_pos hkmax)]))).const_mul sg).pow 3).intervalIntegrable_of_Icc hzb_ge
      have i2 : IntervalIntegrable (fun z => (sg * h' z) ^ 3) volume zbar_b z_i :=
        (((hh'_cont.mono (Icc_subset_Icc_left (le_trans hz_star_b_mem.1.1 hzb_ge))).const_mul sg).pow 3).intervalIntegrable_of_Icc
          (by linarith [div_pos Real.pi_pos (mul_pos two_pos hkmax)])
      have hnn : 0 ≤ ∫ z in z_star_b..zbar_b, (sg * h' z) ^ 3 :=
        intervalIntegral.integral_nonneg hzb_ge fun z hz =>
          pow_nonneg (hb_sign z ⟨hz.1, le_trans hz.2 (by linarith [div_pos Real.pi_pos (mul_pos two_pos hkmax)])⟩) 3
      linarith [intervalIntegral.integral_add_adjacent_intervals i1 i2]
    -- Backward identity: (1/2) ∫_{z_star_b}^{z_i} (sg * h')^3 = ∫_{z_star_b}^{z_i} κ^2 h^2 (sg * h')
    have hbwd_id : (1 / 2 : ℝ) * ∫ z in z_star_b..z_i, (sg * h' z) ^ 3 =
        ∫ z in z_star_b..z_i, (κ z) ^ 2 * (h z) ^ 2 * (sg * h' z) := by
      have hsub_b : Icc z_star_b z_i ⊆ Icc z_o z_i := Icc_subset_Icc_left hz_star_b_mem.1.1
      have hF : ∀ z ∈ Set.uIcc z_star_b z_i,
          HasDerivAt (fun t => (1 / 2 : ℝ) * sg * h t * (h' t) ^ 2)
            ((1 / 2 : ℝ) * (sg * h' z) ^ 3 - (κ z) ^ 2 * (h z) ^ 2 * (sg * h' z)) z := by
        intro z hz
        rw [Set.uIcc_of_le hz_star_b_lt.le] at hz
        have h1 := ((hh z (hsub_b hz)).const_mul ((1 / 2 : ℝ) * sg)).mul ((hh' z (hsub_b hz)).pow 2)
        have hh'' : h'' z = -(κ z) ^ 2 * h z := by linarith [hode z (hsub_b hz)]
        have hsg3 : sg ^ 3 = sg := by rw [show sg ^ 3 = sg ^ 2 * sg by ring, hsg_sq, one_mul]
        convert h1 using 1
        simp only [Pi.pow_apply]
        rw [hh'']; push_cast; rw [mul_pow, hsg3]; ring
      have i1 : IntervalIntegrable (fun z => (1 / 2 : ℝ) * (sg * h' z) ^ 3) volume z_star_b z_i :=
        ((((hh'_cont.mono hsub_b).const_mul sg).pow 3).const_mul (1 / 2 : ℝ)).intervalIntegrable_of_Icc hz_star_b_lt.le
      have i2 : IntervalIntegrable (fun z => (κ z) ^ 2 * (h z) ^ 2 * (sg * h' z)) volume z_star_b z_i :=
        ((((hκ_cont.mono hsub_b).pow 2).mul ((hh_cont.mono hsub_b).pow 2)).mul
          ((hh'_cont.mono hsub_b).const_mul sg)).intervalIntegrable_of_Icc hz_star_b_lt.le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (i1.sub i2)
      simp only [hzi0, hz_star_b_mem.2, mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), sub_self] at hftc
      rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul] at hftc
      linarith
    -- Forward identity: (1/2) ∫_{z_o}^{z_star} (h')^3 = ∫_{z_o}^{z_star} κ^2 h^2 h'
    have hfwd_id := (law1_integral_identities hz_star_gt hz_star_mem.1.2 hh hh' hode
      hκ_cont hh'_cont hzo hzi0 hz_star_mem.2).2
    -- Combine forward and backward into ∫_{z_o}^{z_i} κ^2 h^2 |h'|
    have hfwd_abs : ∫ z in z_o..z_star, (κ z) ^ 2 * (h z) ^ 2 * h' z =
        ∫ z in z_o..z_star, (κ z) ^ 2 * (h z) ^ 2 * |h' z| :=
      intervalIntegral.integral_congr fun z hz => by
        rw [Set.uIcc_of_le hz_star_gt.le] at hz
        rw [abs_of_nonneg (hf_nn z hz)]
    have hbwd_abs : ∫ z in z_star_b..z_i, (κ z) ^ 2 * (h z) ^ 2 * (sg * h' z) =
        ∫ z in z_star_b..z_i, (κ z) ^ 2 * (h z) ^ 2 * |h' z| :=
      intervalIntegral.integral_congr fun z hz => by
        rw [Set.uIcc_of_le hz_star_b_lt.le] at hz
        have hsg_abs : |sg| = 1 := by simp only [sg]; split_ifs <;> norm_num
        rw [← abs_of_nonneg (hb_sign z hz), abs_mul, hsg_abs, one_mul]
    have hcomb : (1 / 2 : ℝ) * ((∫ z in z_o..z_star, (h' z) ^ 3) +
        ∫ z in z_star_b..z_i, (sg * h' z) ^ 3) ≤
        ∫ z in z_o..z_i, (κ z) ^ 2 * (h z) ^ 2 * |h' z| := by
      have hfc : ContinuousOn (fun z => (κ z) ^ 2 * (h z) ^ 2 * |h' z|) (Icc z_o z_i) :=
        ((hκ_cont.pow 2).mul (hh_cont.pow 2)).mul hh'_cont.abs
      have i1 : IntervalIntegrable (fun z => (κ z) ^ 2 * (h z) ^ 2 * |h' z|) volume z_o z_star :=
        (hfc.mono (Icc_subset_Icc_right (le_trans hz_disj hz_star_b_lt.le))).intervalIntegrable_of_Icc hz_star_gt.le
      have i2 : IntervalIntegrable (fun z => (κ z) ^ 2 * (h z) ^ 2 * |h' z|) volume z_star z_star_b :=
        (hfc.mono (Icc_subset_Icc hz_star_gt.le hz_star_b_lt.le)).intervalIntegrable_of_Icc hz_disj
      have i3 : IntervalIntegrable (fun z => (κ z) ^ 2 * (h z) ^ 2 * |h' z|) volume z_star_b z_i :=
        (hfc.mono (Icc_subset_Icc_left (le_trans hz_star_gt.le hz_disj))).intervalIntegrable_of_Icc hz_star_b_lt.le
      have hmid : 0 ≤ ∫ z in z_star..z_star_b, (κ z) ^ 2 * (h z) ^ 2 * |h' z| :=
        intervalIntegral.integral_nonneg hz_disj fun _ _ => by positivity
      have ha1 := intervalIntegral.integral_add_adjacent_intervals i1 i2
      have ha2 := intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3
      linarith
    -- Apply Cauchy-Schwarz on [z_o, z_i] with f = κ^2 h^2, g = |h'|
    have hcs := interval_cauchy_schwarz hzi.le
      (f := fun z => (κ z) ^ 2 * (h z) ^ 2) (g := fun z => |h' z|)
      ((hκ_cont.pow 2).mul (hh_cont.pow 2)) hh'_cont.abs
    have hf2 : (fun z => ((κ z) ^ 2 * (h z) ^ 2) ^ 2) = fun z => (κ z) ^ 4 * (h z) ^ 4 := by
      funext z; ring
    have hg2 : (fun z => |h' z| ^ 2) = fun z => (h' z) ^ 2 := by
      funext z; exact sq_abs (h' z)
    rw [hf2, hg2, ← hCc_eq] at hcs
    have hlhs_ge : (1 + Minv ^ 3) / (3 * kmax) ≤
        ∫ z in z_o..z_i, (κ z) ^ 2 * (h z) ^ 2 * |h' z| := by
      have hsum : 2 / (3 * kmax) * (1 + Minv ^ 3) ≤
          (∫ z in z_o..z_star, (h' z) ^ 3) + ∫ z in z_star_b..z_i, (sg * h' z) ^ 3 := by linarith
      linarith [show (1 / 2 : ℝ) * (2 / (3 * kmax) * (1 + Minv ^ 3)) = (1 + Minv ^ 3) / (3 * kmax) by ring]
    have hsq_le : ((1 + Minv ^ 3) / (3 * kmax)) ^ 2 ≤
        (∫ z in z_o..z_i, (κ z) ^ 4 * (h z) ^ 4) * CcRound κ h z_o z_i :=
      le_trans (pow_le_pow_left₀ (by positivity) hlhs_ge 2) hcs
    have hdiv : ((1 + Minv ^ 3) / (3 * kmax)) ^ 2 / CcRound κ h z_o z_i ≤
        ∫ z in z_o..z_i, (κ z) ^ 4 * (h z) ^ 4 :=
      (div_le_iff₀ hCc_pos).mpr hsq_le
    refine le_trans (le_of_eq ?_) hdiv
    field_simp [hkmax.ne', hCc_pos.ne']; ring
  -- One-parameter Pareto envelope from law1_Cs_family_identity
  have hpareto : ∀ b : ℝ, (1 - Real.sqrt 5) / 4 ≤ b → b ≤ (1 + Real.sqrt 5) / 4 →
      (1 / 2 + b - 2 * b ^ 2) * (Real.pi / (16 * kmax)) * (1 + Minv ^ 4) +
      (1 / 2 + b) * (1 / (9 * kmax ^ 2 * CcRound κ h z_o z_i)) * (1 + Minv ^ 3) ^ 2 ≤
      CsRound κ κ'' h h' z_o z_i := by
    intro b hblo hbhi
    have hCs_eq := law1_Cs_family_identity hzi b hh hh' hκ hκ' hode hκ'_cont hκ''_cont hh'_cont hzo hzi0
    have hids := law1_integral_identities hz_star_gt hz_star_mem.1.2 hh hh' hode hκ_cont hh'_cont hzo hzi0 hz_star_mem.2
    have hb_quad : 0 ≤ 1 / 2 + b - 2 * b ^ 2 := by
      have h1 : 0 ≤ (b - (1 - Real.sqrt 5) / 4) * ((1 + Real.sqrt 5) / 4 - b) :=
        mul_nonneg (sub_nonneg.mpr hblo) (sub_nonneg.mpr hbhi)
      have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hb_lin : 0 ≤ 1 / 2 + b := by
      have hs5 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    rw [hCs_eq]
    have iA : IntervalIntegrable
        (fun z => (1 / 2 + b - 2 * b ^ 2) * (κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2) volume z_o z_i :=
      ((((hκ_cont.pow 2).const_mul (1 / 2 + b - 2 * b ^ 2)).mul (hh_cont.pow 2)).mul
        (hh'_cont.pow 2)).intervalIntegrable_of_Icc hzi.le
    have iB : IntervalIntegrable
        (fun z => (1 / 2 + b) * (κ z) ^ 4 * (h z) ^ 4) volume z_o z_i :=
      (((hκ_cont.pow 4).const_mul (1 / 2 + b)).mul (hh_cont.pow 4)).intervalIntegrable_of_Icc hzi.le
    have iFull : IntervalIntegrable (CsFamilyIntegrand b κ κ' h h') volume z_o z_i := by
      have hc : ContinuousOn (CsFamilyIntegrand b κ κ' h h') (Icc z_o z_i) := by
        unfold CsFamilyIntegrand
        exact ((((((hκ'_cont.mul hh_cont).add
            ((hκ_cont.const_mul (2 - 2 * b)).mul hh'_cont)).pow 2).const_mul (1 / 2 : ℝ)).mul
            (hh_cont.pow 2)).add
          ((((hκ_cont.pow 2).const_mul (1 / 2 + b - 2 * b ^ 2)).mul (hh_cont.pow 2)).mul
            (hh'_cont.pow 2))).add
          (((hκ_cont.pow 4).const_mul (1 / 2 + b)).mul (hh_cont.pow 4))
      exact hc.intervalIntegrable_of_Icc hzi.le
    have hdrop : ∫ z in z_o..z_i,
        ((1 / 2 + b - 2 * b ^ 2) * (κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2 +
         (1 / 2 + b) * (κ z) ^ 4 * (h z) ^ 4) ≤
        ∫ z in z_o..z_i, CsFamilyIntegrand b κ κ' h h' z := by
      refine intervalIntegral.integral_mono_on hzi.le (iA.add iB) iFull fun z _ => ?_
      unfold CsFamilyIntegrand
      have hsq : 0 ≤ (1 / 2 : ℝ) * (κ' z * h z + (2 - 2 * b) * κ z * h' z) ^ 2 * (h z) ^ 2 := by
        positivity
      linarith
    rw [intervalIntegral.integral_add iA iB] at hdrop
    have hA_eq : ∫ z in z_o..z_i, (1 / 2 + b - 2 * b ^ 2) * (κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2 =
        ((1 / 2 + b - 2 * b ^ 2) / 3) * ∫ z in z_o..z_i, (h' z) ^ 4 := by
      have hr : (fun z => (1 / 2 + b - 2 * b ^ 2) * (κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2) =
          fun z => (1 / 2 + b - 2 * b ^ 2) * ((κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2) := by
        funext z; ring
      rw [hr, intervalIntegral.integral_const_mul, hids.1]; ring
    have hB_eq : ∫ z in z_o..z_i, (1 / 2 + b) * (κ z) ^ 4 * (h z) ^ 4 =
        (1 / 2 + b) * ∫ z in z_o..z_i, (κ z) ^ 4 * (h z) ^ 4 := by
      have hr : (fun z => (1 / 2 + b) * (κ z) ^ 4 * (h z) ^ 4) =
          fun z => (1 / 2 + b) * ((κ z) ^ 4 * (h z) ^ 4) := by funext z; ring
      rw [hr, intervalIntegral.integral_const_mul]
    rw [hA_eq, hB_eq] at hdrop
    have h1 := mul_le_mul_of_nonneg_left h4_floor (div_nonneg hb_quad (by norm_num : (0 : ℝ) ≤ 3))
    have h2 := mul_le_mul_of_nonneg_left hκ4_floor hb_lin
    linarith [show (1 / 2 + b - 2 * b ^ 2) / 3 * (3 * Real.pi / (16 * kmax) * (1 + Minv ^ 4)) =
        (1 / 2 + b - 2 * b ^ 2) * (Real.pi / (16 * kmax)) * (1 + Minv ^ 4) by ring,
      show (1 / 2 + b) * (1 / (9 * kmax ^ 2 * CcRound κ h z_o z_i) * (1 + Minv ^ 3) ^ 2) =
        (1 / 2 + b) * (1 / (9 * kmax ^ 2 * CcRound κ h z_o z_i)) * (1 + Minv ^ 3) ^ 2 by ring]
  have halg := pareto_envelope_algebra hkmax hMinv_pos.le hCc_floor hpareto
  exact ⟨hCc_floor, halg.1, hpareto, halg.2.1, halg.2.2.1, halg.2.2.2⟩

/-! ### Helper: Collimation-Limit `C_c` and `C_s` Integral Bounds -/

private lemma law1_collimation_Cc_ge
    {z_o Cc : ℝ} {κ h h' h'' : ℝ → ℝ}
    (hh : ∀ z, z_o ≤ z → HasDerivAt h (h' z) z)
    (hh' : ∀ z, z_o ≤ z → HasDerivAt h' (h'' z) z)
    (hκ_cont : ContinuousOn κ (Ici z_o))
    (hode : ∀ z, z_o ≤ z → h'' z + (κ z) ^ 2 * h z = 0)
    (hzo : h z_o = 0)
    (hCc_tendsto : Tendsto (fun Z => CcRound κ h z_o Z) atTop (𝓝 Cc))
    (hbd_c : Tendsto (fun Z => h' Z * h Z) atTop (𝓝 0)) :
    ∀ Z, z_o ≤ Z → ∫ z in z_o..Z, (h' z) ^ 2 ≤ Cc := by
  have hftc_c : ∀ T, z_o ≤ T → ∫ z in z_o..T, (h' z) ^ 2 = CcRound κ h z_o T + h' T * h T := by
    intro T hT
    have hsub : Icc z_o T ⊆ Ici z_o := fun _ hz => hz.1
    have hh_c : ContinuousOn h (Icc z_o T) := fun z hz => (hh z hz.1).continuousAt.continuousWithinAt
    have hh'_c : ContinuousOn h' (Icc z_o T) := fun z hz => (hh' z hz.1).continuousAt.continuousWithinAt
    have hκ_c : ContinuousOn κ (Icc z_o T) := hκ_cont.mono hsub
    have hF : ∀ z ∈ Set.uIcc z_o T,
        HasDerivAt (fun t => -(h' t * h t)) ((κ z) ^ 2 * (h z) ^ 2 - (h' z) ^ 2) z := by
      intro z hz
      rw [Set.uIcc_of_le hT] at hz
      have h1 := ((hh' z hz.1).mul (hh z hz.1)).neg
      have hh'' : h'' z = -(κ z) ^ 2 * h z := by linarith [hode z hz.1]
      have hval : -(h'' z * h z + h' z * h' z) = (κ z) ^ 2 * (h z) ^ 2 - (h' z) ^ 2 := by rw [hh'']; ring
      rwa [hval] at h1
    have i1 : IntervalIntegrable (fun z => (κ z) ^ 2 * (h z) ^ 2) volume z_o T :=
      ((hκ_c.pow 2).mul (hh_c.pow 2)).intervalIntegrable_of_Icc hT
    have i2 : IntervalIntegrable (fun z => (h' z) ^ 2) volume z_o T :=
      (hh'_c.pow 2).intervalIntegrable_of_Icc hT
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (i1.sub i2)
    rw [intervalIntegral.integral_sub i1 i2, hzo, mul_zero, neg_zero, sub_zero] at hftc
    unfold CcRound; linarith
  intro Z hZ
  have hlim : Tendsto (fun T => ∫ z in z_o..T, (h' z) ^ 2) atTop (𝓝 Cc) := by
    have h1 : Tendsto (fun T => CcRound κ h z_o T + h' T * h T) atTop (𝓝 (Cc + 0)) :=
      hCc_tendsto.add hbd_c
    rw [add_zero] at h1
    refine h1.congr' (eventually_ge_atTop z_o |>.mono fun T hT => (hftc_c T hT).symm)
  refine ge_of_tendsto hlim (eventually_ge_atTop Z |>.mono fun T hZT => ?_)
  have hT : z_o ≤ T := le_trans hZ hZT
  have hh'_c : ContinuousOn h' (Icc z_o T) := fun z hz => (hh' z hz.1).continuousAt.continuousWithinAt
  have i1 : IntervalIntegrable (fun z => (h' z) ^ 2) volume z_o Z :=
    ((hh'_c.mono (Icc_subset_Icc_right hZT)).pow 2).intervalIntegrable_of_Icc hZ
  have i2 : IntervalIntegrable (fun z => (h' z) ^ 2) volume Z T :=
    ((hh'_c.mono (Icc_subset_Icc_left hZ)).pow 2).intervalIntegrable_of_Icc hZT
  have htail : 0 ≤ ∫ z in Z..T, (h' z) ^ 2 := intervalIntegral.integral_nonneg hZT fun _ _ => sq_nonneg _
  linarith [intervalIntegral.integral_add_adjacent_intervals i1 i2]

private lemma law1_collimation_Cs_fourth_ge
    {z_o Cs : ℝ} {κ κ' κ'' h h' h'' : ℝ → ℝ}
    (hh : ∀ z, z_o ≤ z → HasDerivAt h (h' z) z)
    (hh' : ∀ z, z_o ≤ z → HasDerivAt h' (h'' z) z)
    (hκ : ∀ z, z_o ≤ z → HasDerivAt κ (κ' z) z)
    (hκ' : ∀ z, z_o ≤ z → HasDerivAt κ' (κ'' z) z)
    (hode : ∀ z, z_o ≤ z → h'' z + (κ z) ^ 2 * h z = 0)
    (hκ'_cont : ContinuousOn κ' (Ici z_o))
    (hκ''_cont : ContinuousOn κ'' (Ici z_o))
    (hzo : h z_o = 0)
    (hCs_tendsto : Tendsto (fun Z => CsRound κ κ'' h h' z_o Z) atTop (𝓝 Cs))
    (hbd_s1 : Tendsto (fun Z => κ Z * κ' Z * (h Z) ^ 4) atTop (𝓝 0))
    (hbd_s2 : Tendsto (fun Z => (κ Z) ^ 2 * (h Z) ^ 3 * h' Z) atTop (𝓝 0))
    (hbd_s3 : Tendsto (fun Z => h Z * (h' Z) ^ 3) atTop (𝓝 0)) :
    ∀ Z, z_o ≤ Z → (5 / 24 : ℝ) * ∫ z in z_o..Z, (h' z) ^ 4 ≤ Cs := by
  set Bb : ℝ → ℝ := fun t =>
    -(1 / 2 : ℝ) * κ t * κ' t * (h t) ^ 4 + (1 / 4 : ℝ) * (κ t) ^ 2 * (h t) ^ 3 * h' t +
      (1 / 2 : ℝ) * h t * (h' t) ^ 3
  have hftc_s : ∀ T, z_o ≤ T →
      (5 / 24 : ℝ) * ∫ z in z_o..T, (h' z) ^ 4 ≤
        CsRound κ κ'' h h' z_o T - Bb T + (5 / 24 : ℝ) * (h T * (h' T) ^ 3) := by
    intro T hT
    have hsub : Icc z_o T ⊆ Ici z_o := fun _ hz => hz.1
    have hh_c : ContinuousOn h (Icc z_o T) := fun z hz => (hh z hz.1).continuousAt.continuousWithinAt
    have hh'_c : ContinuousOn h' (Icc z_o T) := fun z hz => (hh' z hz.1).continuousAt.continuousWithinAt
    have hκ_c : ContinuousOn κ (Icc z_o T) := fun z hz => (hκ z hz.1).continuousAt.continuousWithinAt
    have hκ'_c : ContinuousOn κ' (Icc z_o T) := hκ'_cont.mono hsub
    have hκ''_c : ContinuousOn κ'' (Icc z_o T) := hκ''_cont.mono hsub
    have hFB : ∀ z ∈ Set.uIcc z_o T,
        HasDerivAt Bb
          (((1 / 2 : ℝ) * (h' z) ^ 4 + (κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2 +
            (1 / 2 : ℝ) * (κ z) ^ 4 * (h z) ^ 4 - (1 / 2 : ℝ) * (κ z) * (κ'' z) * (h z) ^ 4) -
           CsFamilyIntegrand (1 / 4) κ κ' h h' z) z := by
      intro z hz
      rw [Set.uIcc_of_le hT] at hz
      have hd1 := (((hκ z hz.1).const_mul (-(1 / 2 : ℝ))).mul (hκ' z hz.1)).mul ((hh z hz.1).pow 4)
      have hd2 := ((((hκ z hz.1).pow 2).const_mul (1 / 4 : ℝ)).mul ((hh z hz.1).pow 3)).mul (hh' z hz.1)
      have hd3 := ((hh z hz.1).const_mul (1 / 2 : ℝ)).mul ((hh' z hz.1).pow 3)
      have hsum := (hd1.add hd2).add hd3
      have hh'' : h'' z = -(κ z) ^ 2 * h z := by linarith [hode z hz.1]
      convert hsum using 1
      simp only [Pi.pow_apply, Pi.mul_apply]
      unfold CsFamilyIntegrand
      rw [hh'']; push_cast; ring
    have i1 : IntervalIntegrable
        (fun z => (1 / 2 : ℝ) * (h' z) ^ 4 + (κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2 +
          (1 / 2 : ℝ) * (κ z) ^ 4 * (h z) ^ 4 - (1 / 2 : ℝ) * (κ z) * (κ'' z) * (h z) ^ 4) volume z_o T :=
      (((((hh'_c.pow 4).const_mul (1 / 2 : ℝ)).add
        (((hκ_c.pow 2).mul (hh_c.pow 2)).mul (hh'_c.pow 2))).add
        (((hκ_c.pow 4).const_mul (1 / 2 : ℝ)).mul (hh_c.pow 4))).sub
        (((hκ_c.const_mul (1 / 2 : ℝ)).mul hκ''_c).mul (hh_c.pow 4))).intervalIntegrable_of_Icc hT
    have i2 : IntervalIntegrable (CsFamilyIntegrand (1 / 4) κ κ' h h') volume z_o T := by
      have hc : ContinuousOn (CsFamilyIntegrand (1 / 4) κ κ' h h') (Icc z_o T) := by
        unfold CsFamilyIntegrand
        exact ((((((hκ'_c.mul hh_c).add
            ((hκ_c.const_mul (2 - 2 * (1 / 4 : ℝ))).mul hh'_c)).pow 2).const_mul (1 / 2 : ℝ)).mul
            (hh_c.pow 2)).add
          ((((hκ_c.pow 2).const_mul (1 / 2 + (1 / 4 : ℝ) - 2 * (1 / 4 : ℝ) ^ 2)).mul (hh_c.pow 2)).mul
            (hh'_c.pow 2))).add
          (((hκ_c.pow 4).const_mul (1 / 2 + (1 / 4 : ℝ))).mul (hh_c.pow 4))
      exact hc.intervalIntegrable_of_Icc hT
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hFB (i1.sub i2)
    have hB0 : Bb z_o = 0 := by simp [Bb, hzo]
    rw [hB0, sub_zero, intervalIntegral.integral_sub i1 i2] at hftc1
    have hF4 : ∀ z ∈ Set.uIcc z_o T,
        HasDerivAt (fun t => h t * (h' t) ^ 3)
          ((h' z) ^ 4 - 3 * ((κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2)) z := by
      intro z hz
      rw [Set.uIcc_of_le hT] at hz
      have h1 := (hh z hz.1).mul ((hh' z hz.1).pow 3)
      have hh'' : h'' z = -(κ z) ^ 2 * h z := by linarith [hode z hz.1]
      convert h1 using 1
      simp only [Pi.pow_apply]; rw [hh'']; push_cast; ring
    have i4a : IntervalIntegrable (fun z => (h' z) ^ 4) volume z_o T :=
      (hh'_c.pow 4).intervalIntegrable_of_Icc hT
    have i4b : IntervalIntegrable (fun z => (κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2) volume z_o T :=
      (((hκ_c.pow 2).mul (hh_c.pow 2)).mul (hh'_c.pow 2)).intervalIntegrable_of_Icc hT
    have hftc4 := intervalIntegral.integral_eq_sub_of_hasDerivAt hF4 (i4a.sub (i4b.const_mul 3))
    rw [hzo, zero_mul, sub_zero, intervalIntegral.integral_sub i4a (i4b.const_mul 3),
        intervalIntegral.integral_const_mul] at hftc4
    have hdrop : ∫ z in z_o..T, (5 / 8 : ℝ) * ((κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2) ≤
        ∫ z in z_o..T, CsFamilyIntegrand (1 / 4) κ κ' h h' z := by
      refine intervalIntegral.integral_mono_on hT (i4b.const_mul (5 / 8 : ℝ)) i2 fun z _ => ?_
      unfold CsFamilyIntegrand
      have h1 : 0 ≤ (1 / 2 : ℝ) * (κ' z * h z + (2 - 2 * (1 / 4 : ℝ)) * κ z * h' z) ^ 2 * (h z) ^ 2 := by
        positivity
      have h2 : 0 ≤ (1 / 2 + (1 / 4 : ℝ)) * (κ z) ^ 4 * (h z) ^ 4 := by positivity
      linarith
    rw [intervalIntegral.integral_const_mul] at hdrop
    unfold CsRound
    linarith
  have hBb_tendsto : Tendsto Bb atTop (𝓝 0) := by
    have h1 := ((hbd_s1.const_mul (-(1 / 2 : ℝ))).add (hbd_s2.const_mul (1 / 4 : ℝ))).add
      (hbd_s3.const_mul (1 / 2 : ℝ))
    simp only [mul_zero, add_zero] at h1
    refine h1.congr fun t => ?_
    simp only [Bb]; ring
  have hrhs_tendsto : Tendsto (fun T => CsRound κ κ'' h h' z_o T - Bb T + (5 / 24 : ℝ) * (h T * (h' T) ^ 3))
      atTop (𝓝 Cs) := by
    have h1 := (hCs_tendsto.sub hBb_tendsto).add (hbd_s3.const_mul (5 / 24 : ℝ))
    simpa using h1
  intro Z hZ
  refine ge_of_tendsto hrhs_tendsto (eventually_ge_atTop Z |>.mono fun T hZT => ?_)
  have hT : z_o ≤ T := le_trans hZ hZT
  have hh'_c : ContinuousOn h' (Icc z_o T) := fun z hz => (hh' z hz.1).continuousAt.continuousWithinAt
  have i1 : IntervalIntegrable (fun z => (h' z) ^ 4) volume z_o Z :=
    ((hh'_c.mono (Icc_subset_Icc_right hZT)).pow 4).intervalIntegrable_of_Icc hZ
  have i2 : IntervalIntegrable (fun z => (h' z) ^ 4) volume Z T :=
    ((hh'_c.mono (Icc_subset_Icc_left hZ)).pow 4).intervalIntegrable_of_Icc hZT
  have htail : 0 ≤ ∫ z in Z..T, (h' z) ^ 4 := intervalIntegral.integral_nonneg hZT fun _ _ => by positivity
  have hmono4 : ∫ z in z_o..Z, (h' z) ^ 4 ≤ ∫ z in z_o..T, (h' z) ^ 4 := by
    linarith [intervalIntegral.integral_add_adjacent_intervals i1 i2]
  linarith [hftc_s T hT]

/-- Theorem 3.1(iii), collimation (`|M| = ∞`, `M_inv = 0`), with `Cc` and `Cs` given by the
actual collimation limits `CcRound → Cc`, `CsRound → Cs` and vanishing boundary terms. -/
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
    ((3 + Real.sqrt 5) / (36 * kmax ^ 2) ≤ Cs * Cc) := by
  have hκ_cont : ContinuousOn κ (Ici z_o) := fun z hz => (hκ z hz).continuousAt.continuousWithinAt
  have hCc_ge : ∀ Z, z_o ≤ Z → ∫ z in z_o..Z, (h' z) ^ 2 ≤ Cc :=
    law1_collimation_Cc_ge hh hh' hκ_cont hode hzo hCc_tendsto hbd_c
  set zbar := z_o + Real.pi / (2 * kmax)
  have hzbar_gt : z_o < zbar := by simp only [zbar]; linarith [div_pos Real.pi_pos (mul_pos two_pos hkmax)]
  set hbar := fun z => kmax⁻¹ * Real.sin (kmax * (z - z_o))
  set hbar' := fun z => Real.cos (kmax * (z - z_o))
  set hbar'' := fun z => -(kmax ^ 2 * hbar z)
  have hhb_d : ∀ z : ℝ, HasDerivAt hbar (hbar' z) z := fun z => by
    have hlin : HasDerivAt (fun t => kmax * (t - z_o)) kmax z := by
      simpa using ((hasDerivAt_id z).sub_const z_o).const_mul kmax
    have hmul := ((Real.hasDerivAt_sin (kmax * (z - z_o))).comp z hlin).const_mul kmax⁻¹
    have hval : kmax⁻¹ * (Real.cos (kmax * (z - z_o)) * kmax) = hbar' z := by
      simp only [hbar']; field_simp [hkmax.ne']
    rwa [hval] at hmul
  have hhb'_d : ∀ z : ℝ, HasDerivAt hbar' (hbar'' z) z := fun z => by
    have hlin : HasDerivAt (fun t => kmax * (t - z_o)) kmax z := by
      simpa using ((hasDerivAt_id z).sub_const z_o).const_mul kmax
    have hcos := (Real.hasDerivAt_cos (kmax * (z - z_o))).comp z hlin
    have hval : -Real.sin (kmax * (z - z_o)) * kmax = hbar'' z := by
      simp only [hbar'', hbar]; field_simp [hkmax.ne']
    rwa [hval] at hcos
  have hsub : Icc z_o zbar ⊆ Ici z_o := fun _ hz => hz.1
  have hcmp := law1_sturm_picone_comparison hzbar_gt
    (fun z hz => hh z hz.1) (fun z hz => hh' z hz.1)
    (fun z _ => hhb_d z) (fun z _ => hhb'_d z)
    (fun z hz => hode z hz.1) (fun z _ => by simp [hbar''])
    (hκ_cont.mono hsub) continuousOn_const (hh'_cont.mono hsub)
    ((by fun_prop : Continuous hbar').continuousOn) (fun z hz => hbound z hz.1)
    hzo h'zo (by simp [hbar]) (by simp [hbar'])
    (fun z hz => by
      simp only [hbar]
      refine mul_pos (inv_pos.mpr hkmax) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
      · exact mul_pos hkmax (sub_pos.mpr hz.1)
      · have : z - z_o ≤ Real.pi / (2 * kmax) := by linarith [hz.2]
        have := mul_le_mul_of_nonneg_left this hkmax.le
        have hpi2 : kmax * (Real.pi / (2 * kmax)) = Real.pi / 2 := by field_simp [hkmax.ne']
        linarith [Real.pi_pos])
    (fun z hz => by
      simp only [hbar']
      refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
      · have : 0 ≤ kmax * (z - z_o) := mul_nonneg hkmax.le (sub_nonneg.mpr hz.1)
        linarith [Real.pi_pos]
      · have : z - z_o ≤ Real.pi / (2 * kmax) := by linarith [hz.2]
        have := mul_le_mul_of_nonneg_left this hkmax.le
        have hpi2 : kmax * (Real.pi / (2 * kmax)) = Real.pi / 2 := by field_simp [hkmax.ne']
        linarith)
  have hsubst : ∀ n : ℕ, ∫ z in z_o..zbar, (hbar' z) ^ n =
      kmax⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ) ^ n := by
    intro n
    have hcomp1 := intervalIntegral.integral_comp_sub_right (f := fun t => (Real.cos (kmax * t)) ^ n)
      z_o (a := z_o) (b := zbar)
    have hcomp2 := intervalIntegral.integral_comp_mul_left (f := fun θ => (Real.cos θ) ^ n)
      hkmax.ne' (a := (0 : ℝ)) (b := Real.pi / (2 * kmax))
    have hzb : zbar - z_o = Real.pi / (2 * kmax) := by simp [zbar]
    have hkm : kmax * (Real.pi / (2 * kmax)) = Real.pi / 2 := by field_simp [hkmax.ne']
    rw [sub_self, hzb] at hcomp1
    rw [mul_zero, hkm, smul_eq_mul] at hcomp2
    exact hcomp1.trans hcomp2
  have h2_ge : Real.pi / (4 * kmax) ≤ ∫ z in z_o..zbar, (h' z) ^ 2 := by
    have h := hcmp.2.2 2 (by norm_num); simp only [Real.rpow_two] at h
    rw [hsubst 2, integral_cos_sq_half_pi] at h
    refine le_trans (le_of_eq ?_) h; field_simp [hkmax.ne']
  have h3_ge : 2 / (3 * kmax) ≤ ∫ z in z_o..zbar, (h' z) ^ 3 := by
    have h := hcmp.2.2 3 (by norm_num)
    simp only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    rw [hsubst 3, integral_cos_cube_half_pi] at h
    refine le_trans (le_of_eq ?_) h; field_simp [hkmax.ne']
  have h4_ge : 3 * Real.pi / (16 * kmax) ≤ ∫ z in z_o..zbar, (h' z) ^ 4 := by
    have h := hcmp.2.2 4 (by norm_num)
    simp only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    rw [hsubst 4, integral_cos_fourth_half_pi] at h
    refine le_trans (le_of_eq ?_) h; field_simp [hkmax.ne']
  have hCc_floor : Real.pi / (4 * kmax) ≤ Cc := le_trans h2_ge (hCc_ge zbar hzbar_gt.le)
  have hCc_pos : 0 < Cc := lt_of_lt_of_le (by positivity) hCc_floor
  -- Derive the collimation Pareto family bound directly from exact FTC + collimation limits!
  have hCs_family_ge : ∀ b : ℝ, (1 - Real.sqrt 5) / 4 ≤ b → b ≤ (1 + Real.sqrt 5) / 4 →
      ((1 / 2 + b - 2 * b ^ 2) / 3) * (∫ z in z_o..zbar, (h' z) ^ 4) +
      ((1 / 2 + b) / (4 * Cc)) * (∫ z in z_o..zbar, (h' z) ^ 3) ^ 2 ≤ Cs := by
    intro b hblo hbhi
    have hb_quad : 0 ≤ 1 / 2 + b - 2 * b ^ 2 := by
      have h1 : 0 ≤ (b - (1 - Real.sqrt 5) / 4) * ((1 + Real.sqrt 5) / 4 - b) :=
        mul_nonneg (sub_nonneg.mpr hblo) (sub_nonneg.mpr hbhi)
      have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hb_lin : 0 ≤ 1 / 2 + b := by
      have hs5 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    set Bb : ℝ → ℝ := fun t =>
      -(1 / 2 : ℝ) * κ t * κ' t * (h t) ^ 4 + b * (κ t) ^ 2 * (h t) ^ 3 * h' t +
        (1 / 2 : ℝ) * h t * (h' t) ^ 3
    have hftc_T : ∀ T, zbar ≤ T →
        ((1 / 2 + b - 2 * b ^ 2) / 3) * (∫ z in z_o..zbar, (h' z) ^ 4) +
        (1 / 2 + b) * (∫ z in z_o..T, (κ z) ^ 4 * (h z) ^ 4) ≤
          CsRound κ κ'' h h' z_o T - Bb T + ((1 / 2 + b - 2 * b ^ 2) / 3) * (h T * (h' T) ^ 3) := by
      intro T hZT
      have hT : z_o ≤ T := le_trans hzbar_gt.le hZT
      have hsubT : Icc z_o T ⊆ Ici z_o := fun _ hz => hz.1
      have hh_c : ContinuousOn h (Icc z_o T) := fun z hz => (hh z hz.1).continuousAt.continuousWithinAt
      have hh'_c : ContinuousOn h' (Icc z_o T) := fun z hz => (hh' z hz.1).continuousAt.continuousWithinAt
      have hκ_c : ContinuousOn κ (Icc z_o T) := fun z hz => (hκ z hz.1).continuousAt.continuousWithinAt
      have hκ'_c : ContinuousOn κ' (Icc z_o T) := hκ'_cont.mono hsubT
      have hκ''_c : ContinuousOn κ'' (Icc z_o T) := hκ''_cont.mono hsubT
      have hFB : ∀ z ∈ Set.uIcc z_o T,
          HasDerivAt Bb
            (((1 / 2 : ℝ) * (h' z) ^ 4 + (κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2 +
              (1 / 2 : ℝ) * (κ z) ^ 4 * (h z) ^ 4 - (1 / 2 : ℝ) * (κ z) * (κ'' z) * (h z) ^ 4) -
             CsFamilyIntegrand b κ κ' h h' z) z := by
        intro z hz
        rw [Set.uIcc_of_le hT] at hz
        have hd1 := (((hκ z hz.1).const_mul (-(1 / 2 : ℝ))).mul (hκ' z hz.1)).mul ((hh z hz.1).pow 4)
        have hd2 := ((((hκ z hz.1).pow 2).const_mul b).mul ((hh z hz.1).pow 3)).mul (hh' z hz.1)
        have hd3 := ((hh z hz.1).const_mul (1 / 2 : ℝ)).mul ((hh' z hz.1).pow 3)
        have hsum := (hd1.add hd2).add hd3
        have hh'' : h'' z = -(κ z) ^ 2 * h z := by linarith [hode z hz.1]
        convert hsum using 1
        simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply]
        unfold CsFamilyIntegrand
        rw [hh'']; push_cast; ring
      have i1 : IntervalIntegrable
          (fun z => (1 / 2 : ℝ) * (h' z) ^ 4 + (κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2 +
            (1 / 2 : ℝ) * (κ z) ^ 4 * (h z) ^ 4 - (1 / 2 : ℝ) * (κ z) * (κ'' z) * (h z) ^ 4) volume z_o T :=
        (((((hh'_c.pow 4).const_mul (1 / 2 : ℝ)).add
          (((hκ_c.pow 2).mul (hh_c.pow 2)).mul (hh'_c.pow 2))).add
          (((hκ_c.pow 4).const_mul (1 / 2 : ℝ)).mul (hh_c.pow 4))).sub
          (((hκ_c.const_mul (1 / 2 : ℝ)).mul hκ''_c).mul (hh_c.pow 4))).intervalIntegrable_of_Icc hT
      have i2 : IntervalIntegrable (CsFamilyIntegrand b κ κ' h h') volume z_o T := by
        have hc : ContinuousOn (CsFamilyIntegrand b κ κ' h h') (Icc z_o T) := by
          unfold CsFamilyIntegrand
          exact ((((((hκ'_c.mul hh_c).add
              ((hκ_c.const_mul (2 - 2 * b)).mul hh'_c)).pow 2).const_mul (1 / 2 : ℝ)).mul
              (hh_c.pow 2)).add
            ((((hκ_c.pow 2).const_mul (1 / 2 + b - 2 * b ^ 2)).mul (hh_c.pow 2)).mul
              (hh'_c.pow 2))).add
            (((hκ_c.pow 4).const_mul (1 / 2 + b)).mul (hh_c.pow 4))
        exact hc.intervalIntegrable_of_Icc hT
      have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hFB (i1.sub i2)
      have hB0 : Bb z_o = 0 := by simp [Bb, hzo]
      rw [hB0, sub_zero, intervalIntegral.integral_sub i1 i2] at hftc1
      have hF4 : ∀ z ∈ Set.uIcc z_o T,
          HasDerivAt (fun t => h t * (h' t) ^ 3)
            ((h' z) ^ 4 - 3 * ((κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2)) z := by
        intro z hz
        rw [Set.uIcc_of_le hT] at hz
        have h1 := (hh z hz.1).mul ((hh' z hz.1).pow 3)
        have hh'' : h'' z = -(κ z) ^ 2 * h z := by linarith [hode z hz.1]
        convert h1 using 1
        simp only [Pi.pow_apply]; rw [hh'']; push_cast; ring
      have i4a : IntervalIntegrable (fun z => (h' z) ^ 4) volume z_o T :=
        (hh'_c.pow 4).intervalIntegrable_of_Icc hT
      have i4b : IntervalIntegrable (fun z => (κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2) volume z_o T :=
        (((hκ_c.pow 2).mul (hh_c.pow 2)).mul (hh'_c.pow 2)).intervalIntegrable_of_Icc hT
      have hftc4 := intervalIntegral.integral_eq_sub_of_hasDerivAt hF4 (i4a.sub (i4b.const_mul 3))
      rw [hzo, zero_mul, sub_zero, intervalIntegral.integral_sub i4a (i4b.const_mul 3),
          intervalIntegral.integral_const_mul] at hftc4
      have iA : IntervalIntegrable (fun z => (1 / 2 + b - 2 * b ^ 2) * ((κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2)) volume z_o T :=
        i4b.const_mul _
      have iB : IntervalIntegrable (fun z => (1 / 2 + b) * ((κ z) ^ 4 * (h z) ^ 4)) volume z_o T :=
        (((hκ_c.pow 4).mul (hh_c.pow 4)).const_mul _).intervalIntegrable_of_Icc hT
      have hdrop : ∫ z in z_o..T, ((1 / 2 + b - 2 * b ^ 2) * ((κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2) +
            (1 / 2 + b) * ((κ z) ^ 4 * (h z) ^ 4)) ≤
          ∫ z in z_o..T, CsFamilyIntegrand b κ κ' h h' z := by
        refine intervalIntegral.integral_mono_on hT (iA.add iB) i2 fun z _ => ?_
        unfold CsFamilyIntegrand
        have hsq : 0 ≤ (1 / 2 : ℝ) * (κ' z * h z + (2 - 2 * b) * κ z * h' z) ^ 2 * (h z) ^ 2 := by positivity
        linarith
      rw [intervalIntegral.integral_add iA iB, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul] at hdrop
      have i4_1 : IntervalIntegrable (fun z => (h' z) ^ 4) volume z_o zbar :=
        ((hh'_c.mono (Icc_subset_Icc_right hZT)).pow 4).intervalIntegrable_of_Icc hzbar_gt.le
      have i4_2 : IntervalIntegrable (fun z => (h' z) ^ 4) volume zbar T :=
        ((hh'_c.mono (Icc_subset_Icc_left hzbar_gt.le)).pow 4).intervalIntegrable_of_Icc hZT
      have htail4 : 0 ≤ ∫ z in zbar..T, (h' z) ^ 4 := intervalIntegral.integral_nonneg hZT fun _ _ => by positivity
      have hmono4 : ∫ z in z_o..zbar, (h' z) ^ 4 ≤ ∫ z in z_o..T, (h' z) ^ 4 := by
        linarith [intervalIntegral.integral_add_adjacent_intervals i4_1 i4_2]
      have hmul4 := mul_le_mul_of_nonneg_left hmono4 (div_nonneg hb_quad (by norm_num : (0 : ℝ) ≤ 3))
      unfold CsRound
      nlinarith
    have hBb_tendsto : Tendsto Bb atTop (𝓝 0) := by
      have h1 := ((hbd_s1.const_mul (-(1 / 2 : ℝ))).add (hbd_s2.const_mul b)).add
        (hbd_s3.const_mul (1 / 2 : ℝ))
      simp only [mul_zero, add_zero] at h1
      refine h1.congr fun t => ?_
      simp only [Bb]; ring
    have hrhs_tendsto : Tendsto
        (fun T => CsRound κ κ'' h h' z_o T - Bb T + ((1 / 2 + b - 2 * b ^ 2) / 3) * (h T * (h' T) ^ 3))
        atTop (𝓝 Cs) := by
      have h1 := (hCs_tendsto.sub hBb_tendsto).add (hbd_s3.const_mul ((1 / 2 + b - 2 * b ^ 2) / 3))
      simpa using h1
    -- Split into two cases for h' on [z_o, ∞): either h' hits 0 or h' > 0 everywhere!
    by_cases hzero : ∃ z > z_o, h' z = 0
    · rcases hzero with ⟨z0, hz0_gt, hz0_eq⟩
      set Z0 := {z ∈ Icc z_o z0 | h' z = 0}
      have hZ0_ne : Z0.Nonempty := ⟨z0, right_mem_Icc.mpr hz0_gt.le, hz0_eq⟩
      have hZ0_closed : IsClosed Z0 := by
        have : Z0 = Icc z_o z0 ∩ h' ⁻¹' {0} := rfl
        rw [this]
        exact (hh'_cont.mono (fun _ (hz : _ ∈ Icc z_o z0) => hz.1)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
      have hZ0_compact : IsCompact Z0 := isCompact_Icc.of_isClosed_subset hZ0_closed fun _ hz => hz.1
      obtain ⟨z_star, hz_star_mem, hz_star_min⟩ := hZ0_compact.exists_isMinOn hZ0_ne continuousOn_id
      have hz_star_gt : z_o < z_star := lt_of_le_of_ne hz_star_mem.1.1 (fun heq => by
        have := hz_star_mem.2; rw [← heq, h'zo] at this; norm_num at this)
      have hsub_zs : Icc z_o z_star ⊆ Ici z_o := fun _ hz => hz.1
      have hfwd_zs := constant_kmax_forward_comparison hz_star_gt hkmax
        (fun z hz => hh z hz.1) (fun z hz => hh' z hz.1)
        (fun z hz => hode z hz.1) (hκ_cont.mono hsub_zs) (hh'_cont.mono hsub_zs)
        (fun z hz => hbound z hz.1) hzo h'zo hz_star_mem.2
      have hzbar_le_zs : zbar ≤ z_star := hfwd_zs.1
      have hh'_nn_zs : ∀ z ∈ Icc z_o z_star, 0 ≤ h' z := by
        intro z hz
        by_contra hlt
        push Not at hlt
        have hne : z ≠ z_star := fun he => by rw [he, hz_star_mem.2] at hlt; linarith
        have hlt_zs : z < z_star := lt_of_le_of_ne hz.2 hne
        have h0_mem : (0 : ℝ) ∈ Icc (h' z) (h' z_o) := ⟨hlt.le, by rw [h'zo]; norm_num⟩
        obtain ⟨c, hc, hcd⟩ := intermediate_value_Icc' hz.1
          (hh'_cont.mono (fun _ ht => ht.1)) h0_mem
        have hcZ : c ∈ Z0 := ⟨⟨hc.1, le_trans hc.2 (le_trans hz.2 hz_star_mem.1.2)⟩, hcd⟩
        have hmin : z_star ≤ c := hz_star_min hcZ
        linarith [hc.2, hlt_zs]
      -- FTC on -(1/2) h (h')^2 over [z_o, z_star]
      have hh_c_zs : ContinuousOn h (Icc z_o z_star) := fun z hz => (hh z hz.1).continuousAt.continuousWithinAt
      have hF3 : ∀ z ∈ Set.uIcc z_o z_star,
          HasDerivAt (fun t => -(1 / 2 : ℝ) * h t * (h' t) ^ 2)
            ((κ z) ^ 2 * (h z) ^ 2 * h' z - (1 / 2 : ℝ) * (h' z) ^ 3) z := by
        intro z hz
        rw [Set.uIcc_of_le hz_star_gt.le] at hz
        have h1 := ((hh z hz.1).const_mul (-(1 / 2 : ℝ))).mul ((hh' z hz.1).pow 2)
        have hh'' : h'' z = -(κ z) ^ 2 * h z := by linarith [hode z hz.1]
        convert h1 using 1
        simp only [Pi.pow_apply]; rw [hh'']; push_cast; ring
      have i3a : IntervalIntegrable (fun z => (κ z) ^ 2 * (h z) ^ 2 * h' z) volume z_o z_star :=
        ((((hκ_cont.mono hsub_zs).pow 2).mul (hh_c_zs.pow 2)).mul (hh'_cont.mono hsub_zs)).intervalIntegrable_of_Icc hz_star_gt.le
      have i3b : IntervalIntegrable (fun z => (h' z) ^ 3) volume z_o z_star :=
        ((hh'_cont.mono hsub_zs).pow 3).intervalIntegrable_of_Icc hz_star_gt.le
      have hftc3 := intervalIntegral.integral_eq_sub_of_hasDerivAt hF3 (i3a.sub (i3b.const_mul (1 / 2 : ℝ)))
      simp only [hzo, hz_star_mem.2, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, sub_self] at hftc3
      rw [intervalIntegral.integral_sub i3a (i3b.const_mul (1 / 2 : ℝ)), intervalIntegral.integral_const_mul] at hftc3
      have h3_mono : ∫ z in z_o..zbar, (h' z) ^ 3 ≤ ∫ z in z_o..z_star, (h' z) ^ 3 := by
        have i_1 : IntervalIntegrable (fun z => (h' z) ^ 3) volume z_o zbar :=
          ((hh'_cont.mono hsub).pow 3).intervalIntegrable_of_Icc hzbar_gt.le
        have i_2 : IntervalIntegrable (fun z => (h' z) ^ 3) volume zbar z_star :=
          ((hh'_cont.mono (fun _ (hz : _ ∈ Icc zbar z_star) => le_trans hzbar_gt.le hz.1)).pow 3).intervalIntegrable_of_Icc hzbar_le_zs
        have htail : 0 ≤ ∫ z in zbar..z_star, (h' z) ^ 3 :=
          intervalIntegral.integral_nonneg hzbar_le_zs fun z hz => pow_nonneg (hh'_nn_zs z ⟨le_trans hzbar_gt.le hz.1, hz.2⟩) 3
        linarith [intervalIntegral.integral_add_adjacent_intervals i_1 i_2]
      have hcs := interval_cauchy_schwarz hz_star_gt.le
        (f := fun z => (κ z) ^ 2 * (h z) ^ 2) (g := h')
        (((hκ_cont.mono hsub_zs).pow 2).mul (hh_c_zs.pow 2)) (hh'_cont.mono hsub_zs)
      have hf2 : (fun z => ((κ z) ^ 2 * (h z) ^ 2) ^ 2) = fun z => (κ z) ^ 4 * (h z) ^ 4 := by funext z; ring
      rw [hf2] at hcs
      have hκ4_zs : (1 / (4 * Cc)) * (∫ z in z_o..zbar, (h' z) ^ 3) ^ 2 ≤
          ∫ z in z_o..z_star, (κ z) ^ 4 * (h z) ^ 4 := by
        have hlhs_ge : (1 / 2 : ℝ) * ∫ z in z_o..zbar, (h' z) ^ 3 ≤
            ∫ z in z_o..z_star, (κ z) ^ 2 * (h z) ^ 2 * h' z := by linarith
        have hsq_le : ((1 / 2 : ℝ) * ∫ z in z_o..zbar, (h' z) ^ 3) ^ 2 ≤
            (∫ z in z_o..z_star, (κ z) ^ 4 * (h z) ^ 4) * Cc := by
          have h1 := le_trans (pow_le_pow_left₀ (by linarith [h3_ge, div_pos two_pos (mul_pos (by norm_num : (0 : ℝ) < 3) hkmax)]) hlhs_ge 2) hcs
          have hκ4_nn : 0 ≤ ∫ z in z_o..z_star, (κ z) ^ 4 * (h z) ^ 4 :=
            intervalIntegral.integral_nonneg hz_star_gt.le fun _ _ => by positivity
          have h2 := mul_le_mul_of_nonneg_left (hCc_ge z_star hz_star_gt.le) hκ4_nn
          linarith
        have hdiv := (div_le_iff₀ hCc_pos).mpr hsq_le
        refine le_trans (le_of_eq ?_) hdiv
        field_simp [hCc_pos.ne']; ring
      refine ge_of_tendsto hrhs_tendsto (eventually_ge_atTop z_star |>.mono fun T hzsT => ?_)
      have hT_ge : zbar ≤ T := le_trans hzbar_le_zs hzsT
      have hsubT : Icc z_o T ⊆ Ici z_o := fun _ hz => hz.1
      have hh_cT : ContinuousOn h (Icc z_o T) := fun z hz => (hh z hz.1).continuousAt.continuousWithinAt
      have i4_1 : IntervalIntegrable (fun z => (κ z) ^ 4 * (h z) ^ 4) volume z_o z_star :=
        (((hκ_cont.mono hsub_zs).pow 4).mul (hh_c_zs.pow 4)).intervalIntegrable_of_Icc hz_star_gt.le
      have i4_2 : IntervalIntegrable (fun z => (κ z) ^ 4 * (h z) ^ 4) volume z_star T :=
        (((hκ_cont.mono (fun _ (hz : _ ∈ Icc z_star T) => le_trans hz_star_gt.le hz.1)).pow 4).mul
          ((hh_cT.mono (Icc_subset_Icc_left hz_star_gt.le)).pow 4)).intervalIntegrable_of_Icc hzsT
      have htail : 0 ≤ ∫ z in z_star..T, (κ z) ^ 4 * (h z) ^ 4 :=
        intervalIntegral.integral_nonneg hzsT fun _ _ => by positivity
      have hκ4_T : (1 / (4 * Cc)) * (∫ z in z_o..zbar, (h' z) ^ 3) ^ 2 ≤
          ∫ z in z_o..T, (κ z) ^ 4 * (h z) ^ 4 := by
        linarith [intervalIntegral.integral_add_adjacent_intervals i4_1 i4_2]
      have hm := mul_le_mul_of_nonneg_left hκ4_T hb_lin
      linarith [hftc_T T hT_ge, show (1 / 2 + b) * (1 / (4 * Cc) * (∫ z in z_o..zbar, (h' z) ^ 3) ^ 2) =
        (1 / 2 + b) / (4 * Cc) * (∫ z in z_o..zbar, (h' z) ^ 3) ^ 2 by ring]
    · -- Case 2: h' > 0 on all of [z_o, ∞)
      push Not at hzero
      have hh'_pos_all : ∀ z, z_o ≤ z → 0 < h' z := by
        intro z hz
        by_contra hle
        push Not at hle
        have hgt : z_o < z := lt_of_le_of_ne hz (fun he => by rw [← he, h'zo] at hle; linarith)
        have h0_mem : (0 : ℝ) ∈ Icc (h' z) (h' z_o) := ⟨hle, by rw [h'zo]; norm_num⟩
        obtain ⟨c, hc, hcd⟩ := intermediate_value_Icc' hgt.le (hh'_cont.mono (fun _ ht => ht.1)) h0_mem
        have hc_gt : z_o < c := lt_of_le_of_ne hc.1 (fun he => by rw [← he, h'zo] at hcd; norm_num at hcd)
        exact hzero c hc_gt hcd
      -- For every T ≥ zbar, FTC on -(1/2) h (h')^2 + Cauchy-Schwarz gives lower bound approaching (1/(4 Cc))(∫_{z_o}^{zbar} (h')^3)^2
      set I3 := ∫ z in z_o..zbar, (h' z) ^ 3
      have hI3_pos : 0 < I3 := lt_of_lt_of_le (by positivity) h3_ge
      have hlim_lhs : Tendsto
          (fun T => ((1 / 2 + b - 2 * b ^ 2) / 3) * (∫ z in z_o..zbar, (h' z) ^ 4) +
            ((1 / 2 + b) / Cc) * (max 0 ((1 / 2 : ℝ) * I3 - (1 / 2 : ℝ) * (h T * (h' T) ^ 2))) ^ 2)
          atTop (𝓝 (((1 / 2 + b - 2 * b ^ 2) / 3) * (∫ z in z_o..zbar, (h' z) ^ 4) +
            ((1 / 2 + b) / (4 * Cc)) * I3 ^ 2)) := by
        have h1 : Tendsto (fun T => max (0 : ℝ) ((1 / 2 : ℝ) * I3 - (1 / 2 : ℝ) * (h T * (h' T) ^ 2)))
            atTop (𝓝 (max (0 : ℝ) ((1 / 2 : ℝ) * I3 - (1 / 2 : ℝ) * 0))) :=
          tendsto_const_nhds.max (tendsto_const_nhds.sub (hbd_s4.const_mul (1 / 2 : ℝ)))
        rw [mul_zero, sub_zero, max_eq_right (by linarith)] at h1
        have h2 := (tendsto_const_nhds (x := ((1 / 2 + b - 2 * b ^ 2) / 3) * (∫ z in z_o..zbar, (h' z) ^ 4))).add
          ((h1.pow 2).const_mul ((1 / 2 + b) / Cc))
        have heq : (1 / 2 + b) / Cc * ((1 / 2 : ℝ) * I3) ^ 2 = (1 / 2 + b) / (4 * Cc) * I3 ^ 2 := by ring
        rwa [heq] at h2
      refine le_of_tendsto_of_tendsto hlim_lhs hrhs_tendsto (eventually_ge_atTop zbar |>.mono fun T hZT => ?_)
      have hT : z_o ≤ T := le_trans hzbar_gt.le hZT
      have hsubT : Icc z_o T ⊆ Ici z_o := fun _ hz => hz.1
      have hh_cT : ContinuousOn h (Icc z_o T) := fun z hz => (hh z hz.1).continuousAt.continuousWithinAt
      have hF3 : ∀ z ∈ Set.uIcc z_o T,
          HasDerivAt (fun t => -(1 / 2 : ℝ) * h t * (h' t) ^ 2)
            ((κ z) ^ 2 * (h z) ^ 2 * h' z - (1 / 2 : ℝ) * (h' z) ^ 3) z := by
        intro z hz
        rw [Set.uIcc_of_le hT] at hz
        have h1 := ((hh z hz.1).const_mul (-(1 / 2 : ℝ))).mul ((hh' z hz.1).pow 2)
        have hh'' : h'' z = -(κ z) ^ 2 * h z := by linarith [hode z hz.1]
        convert h1 using 1
        simp only [Pi.pow_apply]; rw [hh'']; push_cast; ring
      have i3a : IntervalIntegrable (fun z => (κ z) ^ 2 * (h z) ^ 2 * h' z) volume z_o T :=
        ((((hκ_cont.mono hsubT).pow 2).mul (hh_cT.pow 2)).mul (hh'_cont.mono hsubT)).intervalIntegrable_of_Icc hT
      have i3b : IntervalIntegrable (fun z => (h' z) ^ 3) volume z_o T :=
        ((hh'_cont.mono hsubT).pow 3).intervalIntegrable_of_Icc hT
      have hftc3 := intervalIntegral.integral_eq_sub_of_hasDerivAt hF3 (i3a.sub (i3b.const_mul (1 / 2 : ℝ)))
      simp only [hzo, mul_zero, zero_mul, sub_zero] at hftc3
      rw [intervalIntegral.integral_sub i3a (i3b.const_mul (1 / 2 : ℝ)), intervalIntegral.integral_const_mul] at hftc3
      have h3_mono : I3 ≤ ∫ z in z_o..T, (h' z) ^ 3 := by
        have i_1 : IntervalIntegrable (fun z => (h' z) ^ 3) volume z_o zbar :=
          ((hh'_cont.mono hsub).pow 3).intervalIntegrable_of_Icc hzbar_gt.le
        have i_2 : IntervalIntegrable (fun z => (h' z) ^ 3) volume zbar T :=
          ((hh'_cont.mono (fun _ (hz : _ ∈ Icc zbar T) => le_trans hzbar_gt.le hz.1)).pow 3).intervalIntegrable_of_Icc hZT
        have htail : 0 ≤ ∫ z in zbar..T, (h' z) ^ 3 :=
          intervalIntegral.integral_nonneg hZT fun z hz => pow_nonneg (hh'_pos_all z (le_trans hzbar_gt.le hz.1)).le 3
        linarith [intervalIntegral.integral_add_adjacent_intervals i_1 i_2]
      have hint_nn : 0 ≤ ∫ z in z_o..T, (κ z) ^ 2 * (h z) ^ 2 * h' z :=
        intervalIntegral.integral_nonneg hT fun z hz => mul_nonneg (by positivity) (hh'_pos_all z hz.1).le
      have hmax_le : max (0 : ℝ) ((1 / 2 : ℝ) * I3 - (1 / 2 : ℝ) * (h T * (h' T) ^ 2)) ≤
          ∫ z in z_o..T, (κ z) ^ 2 * (h z) ^ 2 * h' z := max_le hint_nn (by linarith)
      have hcs := interval_cauchy_schwarz hT
        (f := fun z => (κ z) ^ 2 * (h z) ^ 2) (g := h')
        (((hκ_cont.mono hsubT).pow 2).mul (hh_cT.pow 2)) (hh'_cont.mono hsubT)
      have hf2 : (fun z => ((κ z) ^ 2 * (h z) ^ 2) ^ 2) = fun z => (κ z) ^ 4 * (h z) ^ 4 := by funext z; ring
      rw [hf2] at hcs
      have hsq_le : (max (0 : ℝ) ((1 / 2 : ℝ) * I3 - (1 / 2 : ℝ) * (h T * (h' T) ^ 2))) ^ 2 ≤
          (∫ z in z_o..T, (κ z) ^ 4 * (h z) ^ 4) * Cc := by
        have h1 := le_trans (pow_le_pow_left₀ (le_max_left _ _) hmax_le 2) hcs
        have hκ4_nn : 0 ≤ ∫ z in z_o..T, (κ z) ^ 4 * (h z) ^ 4 :=
          intervalIntegral.integral_nonneg hT fun _ _ => by positivity
        have h2 := mul_le_mul_of_nonneg_left (hCc_ge T hT) hκ4_nn
        linarith
      have hdiv : (max (0 : ℝ) ((1 / 2 : ℝ) * I3 - (1 / 2 : ℝ) * (h T * (h' T) ^ 2))) ^ 2 / Cc ≤
          ∫ z in z_o..T, (κ z) ^ 4 * (h z) ^ 4 := (div_le_iff₀ hCc_pos).mpr hsq_le
      have hm := mul_le_mul_of_nonneg_left hdiv hb_lin
      linarith [hftc_T T hZT, show (1 / 2 + b) * ((max (0 : ℝ) ((1 / 2 : ℝ) * I3 - (1 / 2 : ℝ) * (h T * (h' T) ^ 2))) ^ 2 / Cc) =
        (1 / 2 + b) / Cc * (max (0 : ℝ) ((1 / 2 : ℝ) * I3 - (1 / 2 : ℝ) * (h T * (h' T) ^ 2))) ^ 2 by ring]
  have hpareto : ∀ b : ℝ, (1 - Real.sqrt 5) / 4 ≤ b → b ≤ (1 + Real.sqrt 5) / 4 →
      (1 / 2 + b - 2 * b ^ 2) * (Real.pi / (16 * kmax)) +
      (1 / 2 + b) * (1 / (9 * kmax ^ 2 * Cc)) ≤ Cs := by
    intro b hblo hbhi
    have hb_quad : 0 ≤ 1 / 2 + b - 2 * b ^ 2 := by
      have h1 : 0 ≤ (b - (1 - Real.sqrt 5) / 4) * ((1 + Real.sqrt 5) / 4 - b) :=
        mul_nonneg (sub_nonneg.mpr hblo) (sub_nonneg.mpr hbhi)
      have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hb_lin : 0 ≤ 1 / 2 + b := by
      have hs5 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hinst := hCs_family_ge b hblo hbhi
    have h3_sq : (2 / (3 * kmax)) ^ 2 ≤ (∫ z in z_o..zbar, (h' z) ^ 3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h3_ge 2
    have h1 := mul_le_mul_of_nonneg_left h4_ge (div_nonneg hb_quad (by norm_num : (0 : ℝ) ≤ 3))
    have h2 := mul_le_mul_of_nonneg_left h3_sq (div_nonneg hb_lin (by positivity : (0 : ℝ) ≤ 4 * Cc))
    have hr1 : (1 / 2 + b - 2 * b ^ 2) / 3 * (3 * Real.pi / (16 * kmax)) =
        (1 / 2 + b - 2 * b ^ 2) * (Real.pi / (16 * kmax)) := by ring
    have hr2 : (1 / 2 + b) / (4 * Cc) * (2 / (3 * kmax)) ^ 2 =
        (1 / 2 + b) * (1 / (9 * kmax ^ 2 * Cc)) := by ring
    linarith
  have halg := pareto_envelope_algebra (M_inv := 0) hkmax le_rfl (by simpa using hCc_floor)
    (fun b h1 h2 => by simpa using hpareto b h1 h2)
  refine ⟨hCc_floor, by simpa using halg.1, hpareto, ?_, ?_⟩
  · simpa using halg.2.2.1
  · simpa using halg.2.2.2

/-! ### Part (iv): 3D Clear-Bore Excesses for Field-Free and Low-Field Specimens -/

/-- Theorem 3.1(iv): Clear-bore ramp envelope domination and excess floors `Φ_c(Λ, η)`, `Φ_s(Λ, η)`. -/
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
    (Φ_s / kmax ≤ CsRound κ κ'' h h' z_o z_i) := by
  dsimp only
  have hh_cont : ContinuousOn h (Icc z_o z_i) := fun z hz => (hh z hz).continuousAt.continuousWithinAt
  have hκ_cont : ContinuousOn κ (Icc z_o z_i) := fun z hz => (hκ z hz).continuousAt.continuousWithinAt
  -- 1. Pointwise ramp envelope domination
  have hramp : ∀ z ∈ Icc z_o z_i, |κ z| ≤ rampEnvelope kmax η cg R z_o z := by
    intro z hz
    unfold rampEnvelope
    refine le_min (hκ_max z hz) ?_
    have hlip := (convex_Icc z_o z_i).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hκ t ht).hasDerivWithinAt)
      (fun t ht => by simpa [Real.norm_eq_abs] using hκ'_max t ht)
      (left_mem_Icc.mpr hzi.le) hz
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hz.1)] at hlip
    have htri : |κ z| - |κ z_o| ≤ |κ z - κ z_o| := abs_sub_abs_le_abs_sub _ _
    linarith
  have hramp_cont : ContinuousOn (rampEnvelope kmax η cg R z_o) (Icc z_o zbar) := by
    unfold rampEnvelope
    exact (by fun_prop : Continuous fun z : ℝ =>
      min kmax (η * kmax + cg * kmax / R * (z - z_o))).continuousOn
  -- 1b. Derive zbar ≤ z_i by Sturm-Picone comparison!
  have hz_le : zbar ≤ z_i := by
    by_contra hlt
    push Not at hlt
    have hsub_i : Icc z_o z_i ⊆ Icc z_o zbar := Icc_subset_Icc_right hlt.le
    have hcmp_i := law1_sturm_picone_comparison hzi hh hh'
      (fun z hz => hhbar z (hsub_i hz)) (fun z hz => hhbar' z (hsub_i hz))
      hode (fun z hz => hode_bar z (hsub_i hz)) hκ_cont (hramp_cont.mono hsub_i)
      hh'_cont (hhbar'_cont.mono hsub_i) hramp hzo h'zo hbar_zo hbar'_zo
      (fun z hz => hbar_pos z ⟨hz.1, le_trans hz.2 hlt.le⟩)
      (fun z hz => hbar'_nonneg z (hsub_i hz))
    have hpos_zi := (hcmp_i.1 z_i ⟨hzi, le_rfl⟩).2
    linarith [hzi0]
  have hramp_le_kmax : ∀ z ∈ Icc z_o zbar, |rampEnvelope kmax η cg R z_o z| ≤ kmax := by
    intro z hz
    unfold rampEnvelope
    have hnn : 0 ≤ min kmax (η * kmax + cg * kmax / R * (z - z_o)) :=
      le_min hkmax.le (by have := sub_nonneg.mpr hz.1; positivity)
    rw [abs_of_nonneg hnn]
    exact min_le_left _ _
  -- 2. Strict excess: compare hbar against kmax⁻¹ * sin(kmax (z - z_o))
  have hbar_cmp := constant_kmax_forward_comparison hzbar hkmax hhbar hhbar' hode_bar
    hramp_cont hhbar'_cont hramp_le_kmax hbar_zo hbar'_zo hbar'_end
  set z0_sin := z_o + Real.pi / (2 * kmax)
  have hz0_gt : z_o < z0_sin := by simp only [z0_sin]; linarith [div_pos Real.pi_pos (mul_pos two_pos hkmax)]
  have hstrict_point : ∃ z1 ∈ Ioo z_o z0_sin, Real.cos (kmax * (z1 - z_o)) < hbar' z1 := by
    -- On [z_o, z_o + δ], rampEnvelope < kmax strictly since η < 1, so W' > 0 strictly!
    set hsin := fun z => kmax⁻¹ * Real.sin (kmax * (z - z_o))
    set hsin' := fun z => Real.cos (kmax * (z - z_o))
    set W := fun z => hbar' z * hsin z - hbar z * hsin' z
    set δ := min (Real.pi / (2 * kmax)) ((1 - η) * R / (2 * cg))
    have hδ_pos : 0 < δ := lt_min (div_pos Real.pi_pos (mul_pos two_pos hkmax))
      (div_pos (mul_pos (sub_pos.mpr hη1) hR) (mul_pos two_pos hcg))
    set z1 := z_o + δ / 2
    have hz1_mem : z1 ∈ Ioo z_o z0_sin := ⟨by simp [z1]; linarith, by
      simp only [z1, z0_sin]; linarith [min_le_left (Real.pi / (2 * kmax)) ((1 - η) * R / (2 * cg))]⟩
    have hz1_le_zbar : z1 ≤ zbar := le_trans hz1_mem.2.le hbar_cmp.1
    have hW_deriv : ∀ z ∈ Icc z_o z1,
        HasDerivAt W ((kmax ^ 2 - (rampEnvelope kmax η cg R z_o z) ^ 2) * hbar z * hsin z) z := by
      intro z hz
      have hzb : z ∈ Icc z_o zbar := ⟨hz.1, le_trans hz.2 hz1_le_zbar⟩
      have hlin : HasDerivAt (fun t => kmax * (t - z_o)) kmax z := by
        simpa using ((hasDerivAt_id z).sub_const z_o).const_mul kmax
      have hd_s : HasDerivAt hsin (hsin' z) z := by
        have hmul := ((Real.hasDerivAt_sin (kmax * (z - z_o))).comp z hlin).const_mul kmax⁻¹
        have hval : kmax⁻¹ * (Real.cos (kmax * (z - z_o)) * kmax) = hsin' z := by
          simp only [hsin']; field_simp [hkmax.ne']
        rwa [hval] at hmul
      have hd_s' : HasDerivAt hsin' (-(kmax ^ 2 * hsin z)) z := by
        have hcos := (Real.hasDerivAt_cos (kmax * (z - z_o))).comp z hlin
        have hval : -Real.sin (kmax * (z - z_o)) * kmax = -(kmax ^ 2 * hsin z) := by
          simp only [hsin]; field_simp [hkmax.ne']
        rwa [hval] at hcos
      have h1 := ((hhbar' z hzb).mul hd_s).sub ((hhbar z hzb).mul hd_s')
      have hhb'' : hbar'' z = -(rampEnvelope kmax η cg R z_o z) ^ 2 * hbar z := by
        linarith [hode_bar z hzb]
      have hval : (hbar'' z * hsin z + hbar' z * hsin' z) -
          (hbar' z * hsin' z + hbar z * -(kmax ^ 2 * hsin z)) =
          (kmax ^ 2 - (rampEnvelope kmax η cg R z_o z) ^ 2) * hbar z * hsin z := by
        rw [hhb'']; ring
      rwa [hval] at h1
    have hramp_lt : ∀ z ∈ Icc z_o z1, rampEnvelope kmax η cg R z_o z < kmax := by
      intro z hz
      unfold rampEnvelope
      refine lt_of_le_of_lt (min_le_right _ _) ?_
      have hz_sub : z - z_o ≤ (1 - η) * R / (2 * cg) := by
        have h1 : z - z_o ≤ δ / 2 := by simp only [z1] at hz; linarith [hz.2]
        have h2 : δ ≤ (1 - η) * R / (2 * cg) := min_le_right _ _
        linarith
      have hmul := mul_le_mul_of_nonneg_left hz_sub (by positivity : 0 ≤ cg * kmax / R)
      have hsimpl : cg * kmax / R * ((1 - η) * R / (2 * cg)) = (1 - η) * kmax / 2 := by
        field_simp [hR.ne', hcg.ne']
      nlinarith
    have hW_pos : 0 < W z1 := by
      have hftc : ∫ z in z_o..z1,
          (kmax ^ 2 - (rampEnvelope kmax η cg R z_o z) ^ 2) * hbar z * hsin z = W z1 - W z_o := by
        have hc : ContinuousOn
            (fun z => (kmax ^ 2 - (rampEnvelope kmax η cg R z_o z) ^ 2) * hbar z * hsin z)
            (Icc z_o z1) := by
          have hhb_c : ContinuousOn hbar (Icc z_o z1) := fun z hz =>
            (hhbar z ⟨hz.1, le_trans hz.2 hz1_le_zbar⟩).continuousAt.continuousWithinAt
          have hs_c : ContinuousOn hsin (Icc z_o z1) := (by fun_prop : Continuous hsin).continuousOn
          exact ((continuousOn_const.sub ((hramp_cont.mono (Icc_subset_Icc_right hz1_le_zbar)).pow 2)).mul
            hhb_c).mul hs_c
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun z hz => hW_deriv z (by rwa [Set.uIcc_of_le hz1_mem.1.le] at hz))
          (hc.intervalIntegrable_of_Icc hz1_mem.1.le)
      have hW0 : W z_o = 0 := by simp [W, hbar_zo, hsin]
      rw [hW0, sub_zero] at hftc
      rw [← hftc]
      have hc : ContinuousOn
          (fun z => (kmax ^ 2 - (rampEnvelope kmax η cg R z_o z) ^ 2) * hbar z * hsin z)
          (Icc z_o z1) := by
        have hhb_c : ContinuousOn hbar (Icc z_o z1) := fun z hz =>
          (hhbar z ⟨hz.1, le_trans hz.2 hz1_le_zbar⟩).continuousAt.continuousWithinAt
        have hs_c : ContinuousOn hsin (Icc z_o z1) := (by fun_prop : Continuous hsin).continuousOn
        exact ((continuousOn_const.sub ((hramp_cont.mono (Icc_subset_Icc_right hz1_le_zbar)).pow 2)).mul
          hhb_c).mul hs_c
      have hnn : ∀ z ∈ Ioc z_o z1,
          0 ≤ (kmax ^ 2 - (rampEnvelope kmax η cg R z_o z) ^ 2) * hbar z * hsin z := by
        intro z hz
        have hzb : z ∈ Ioc z_o zbar := ⟨hz.1, le_trans hz.2 hz1_le_zbar⟩
        have hlt := hramp_lt z ⟨hz.1.le, hz.2⟩
        have hr_nn : 0 ≤ rampEnvelope kmax η cg R z_o z := by
          unfold rampEnvelope; exact le_min hkmax.le (by have := sub_nonneg.mpr hz.1.le; positivity)
        have hdiff : 0 < kmax ^ 2 - (rampEnvelope kmax η cg R z_o z) ^ 2 := by nlinarith
        have hsp : 0 < hsin z := by
          simp only [hsin]
          refine mul_pos (inv_pos.mpr hkmax) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
          · exact mul_pos hkmax (sub_pos.mpr hz.1)
          · have : z - z_o < Real.pi / (2 * kmax) := by linarith [hz.2, hz1_mem.2]
            have := mul_lt_mul_of_pos_left this hkmax
            have hpi2 : kmax * (Real.pi / (2 * kmax)) = Real.pi / 2 := by field_simp [hkmax.ne']
            linarith [Real.pi_pos]
        exact mul_nonneg (mul_nonneg hdiff.le (hbar_pos z hzb).le) hsp.le
      refine intervalIntegral.integral_pos hz1_mem.1 hc hnn ⟨z1, right_mem_Icc.mpr hz1_mem.1.le, ?_⟩
      have hlt := hramp_lt z1 (right_mem_Icc.mpr hz1_mem.1.le)
      have hr_nn : 0 ≤ rampEnvelope kmax η cg R z_o z1 := by
        unfold rampEnvelope; exact le_min hkmax.le (by have := sub_nonneg.mpr hz1_mem.1.le; positivity)
      have hdiff : 0 < kmax ^ 2 - (rampEnvelope kmax η cg R z_o z1) ^ 2 := by nlinarith
      have hsp : 0 < hsin z1 := by
        simp only [hsin]
        refine mul_pos (inv_pos.mpr hkmax) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
        · exact mul_pos hkmax (sub_pos.mpr hz1_mem.1)
        · have : z1 - z_o < Real.pi / (2 * kmax) := by linarith [hz1_mem.2]
          have := mul_lt_mul_of_pos_left this hkmax
          have hpi2 : kmax * (Real.pi / (2 * kmax)) = Real.pi / 2 := by field_simp [hkmax.ne']
          linarith [Real.pi_pos]
      exact mul_pos (mul_pos hdiff (hbar_pos z1 ⟨hz1_mem.1, hz1_le_zbar⟩)) hsp
    -- From W z1 = hbar' z1 * hsin z1 - hbar z1 * hsin' z1 > 0 and hbar z1 ≥ hsin z1 > 0, hsin' z1 > 0:
    have hsin_pos1 : 0 < hsin z1 := by
      simp only [hsin]
      refine mul_pos (inv_pos.mpr hkmax) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
      · exact mul_pos hkmax (sub_pos.mpr hz1_mem.1)
      · have : z1 - z_o < Real.pi / (2 * kmax) := by linarith [hz1_mem.2]
        have := mul_lt_mul_of_pos_left this hkmax
        have hpi2 : kmax * (Real.pi / (2 * kmax)) = Real.pi / 2 := by field_simp [hkmax.ne']
        linarith [Real.pi_pos]
    have hsin'_pos1 : 0 < hsin' z1 := by
      simp only [hsin']
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · have : 0 < kmax * (z1 - z_o) := mul_pos hkmax (sub_pos.mpr hz1_mem.1)
        linarith [Real.pi_pos]
      · have : z1 - z_o < Real.pi / (2 * kmax) := by linarith [hz1_mem.2]
        have := mul_lt_mul_of_pos_left this hkmax
        have hpi2 : kmax * (Real.pi / (2 * kmax)) = Real.pi / 2 := by field_simp [hkmax.ne']
        linarith
    have hhb_ge_sin : hsin z1 ≤ hbar z1 := by
      have hcmp_sin := law1_sturm_picone_comparison hz0_gt
        (kbar := fun _ => kmax) (hbar := hsin) (hbar' := hsin') (hbar'' := fun z => -(kmax ^ 2 * hsin z))
        (fun z hz => hhbar z ⟨hz.1, le_trans hz.2 hbar_cmp.1⟩)
        (fun z hz => hhbar' z ⟨hz.1, le_trans hz.2 hbar_cmp.1⟩)
        (fun z _ => by
          have hlin : HasDerivAt (fun t => kmax * (t - z_o)) kmax z := by
            simpa using ((hasDerivAt_id z).sub_const z_o).const_mul kmax
          have hmul := ((Real.hasDerivAt_sin (kmax * (z - z_o))).comp z hlin).const_mul kmax⁻¹
          have hval : kmax⁻¹ * (Real.cos (kmax * (z - z_o)) * kmax) = hsin' z := by
            simp only [hsin']; field_simp [hkmax.ne']
          rwa [hval] at hmul)
        (fun z _ => by
          have hlin : HasDerivAt (fun t => kmax * (t - z_o)) kmax z := by
            simpa using ((hasDerivAt_id z).sub_const z_o).const_mul kmax
          have hcos := (Real.hasDerivAt_cos (kmax * (z - z_o))).comp z hlin
          have hval : -Real.sin (kmax * (z - z_o)) * kmax = -(kmax ^ 2 * hsin z) := by
            simp only [hsin]; field_simp [hkmax.ne']
          rwa [hval] at hcos)
        (fun z hz => hode_bar z ⟨hz.1, le_trans hz.2 hbar_cmp.1⟩)
        (fun _ _ => by ring)
        (hramp_cont.mono (Icc_subset_Icc_right hbar_cmp.1)) continuousOn_const
        (hhbar'_cont.mono (Icc_subset_Icc_right hbar_cmp.1))
        ((by fun_prop : Continuous hsin').continuousOn)
        (fun z hz => hramp_le_kmax z ⟨hz.1, le_trans hz.2 hbar_cmp.1⟩)
        hbar_zo hbar'_zo (by simp [hsin]) (by simp [hsin'])
        (fun z hz => by
          simp only [hsin]
          refine mul_pos (inv_pos.mpr hkmax) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
          · exact mul_pos hkmax (sub_pos.mpr hz.1)
          · have : z - z_o ≤ Real.pi / (2 * kmax) := by linarith [hz.2]
            have := mul_le_mul_of_nonneg_left this hkmax.le
            have hpi2 : kmax * (Real.pi / (2 * kmax)) = Real.pi / 2 := by field_simp [hkmax.ne']
            linarith [Real.pi_pos])
        (fun z hz => by
          simp only [hsin']
          refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
          · have : 0 ≤ kmax * (z - z_o) := mul_nonneg hkmax.le (sub_nonneg.mpr hz.1)
            linarith [Real.pi_pos]
          · have : z - z_o ≤ Real.pi / (2 * kmax) := by linarith [hz.2]
            have := mul_le_mul_of_nonneg_left this hkmax.le
            have hpi2 : kmax * (Real.pi / (2 * kmax)) = Real.pi / 2 := by field_simp [hkmax.ne']
            linarith)
      exact (hcmp_sin.1 z1 ⟨hz1_mem.1, hz1_mem.2.le⟩).1
    refine ⟨z1, hz1_mem, ?_⟩
    simp only [W] at hW_pos
    nlinarith
  -- From hstrict_point + hbar' ≥ cos on [z_o, z0_sin], deduce strict Φ_c > π/4 and Φ_s > 5π/128!
  have hcos_le : ∀ z ∈ Icc z_o z0_sin, Real.cos (kmax * (z - z_o)) ≤ hbar' z ∧ 0 ≤ Real.cos (kmax * (z - z_o)) := by
    have hcmp_sin := law1_sturm_picone_comparison hz0_gt
      (kbar := fun _ => kmax)
      (hbar := fun z => kmax⁻¹ * Real.sin (kmax * (z - z_o)))
      (hbar' := fun z => Real.cos (kmax * (z - z_o)))
      (hbar'' := fun z => -(kmax ^ 2 * (kmax⁻¹ * Real.sin (kmax * (z - z_o)))))
      (fun z hz => hhbar z ⟨hz.1, le_trans hz.2 hbar_cmp.1⟩)
      (fun z hz => hhbar' z ⟨hz.1, le_trans hz.2 hbar_cmp.1⟩)
      (fun z _ => by
        have hlin : HasDerivAt (fun t => kmax * (t - z_o)) kmax z := by
          simpa using ((hasDerivAt_id z).sub_const z_o).const_mul kmax
        have hmul := ((Real.hasDerivAt_sin (kmax * (z - z_o))).comp z hlin).const_mul kmax⁻¹
        have hval : kmax⁻¹ * (Real.cos (kmax * (z - z_o)) * kmax) = Real.cos (kmax * (z - z_o)) := by
          field_simp [hkmax.ne']
        rwa [hval] at hmul)
      (fun z _ => by
        have hlin : HasDerivAt (fun t => kmax * (t - z_o)) kmax z := by
          simpa using ((hasDerivAt_id z).sub_const z_o).const_mul kmax
        have hcos := (Real.hasDerivAt_cos (kmax * (z - z_o))).comp z hlin
        have hval : -Real.sin (kmax * (z - z_o)) * kmax = -(kmax ^ 2 * (kmax⁻¹ * Real.sin (kmax * (z - z_o)))) := by
          field_simp [hkmax.ne']
        rwa [hval] at hcos)
      (fun z hz => hode_bar z ⟨hz.1, le_trans hz.2 hbar_cmp.1⟩)
      (fun _ _ => by ring)
      (hramp_cont.mono (Icc_subset_Icc_right hbar_cmp.1)) continuousOn_const
      (hhbar'_cont.mono (Icc_subset_Icc_right hbar_cmp.1))
      ((by fun_prop : Continuous fun z : ℝ => Real.cos (kmax * (z - z_o))).continuousOn)
      (fun z hz => hramp_le_kmax z ⟨hz.1, le_trans hz.2 hbar_cmp.1⟩)
      hbar_zo hbar'_zo (by simp) (by simp)
      (fun z hz => by
        refine mul_pos (inv_pos.mpr hkmax) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
        · exact mul_pos hkmax (sub_pos.mpr hz.1)
        · have : z - z_o ≤ Real.pi / (2 * kmax) := by linarith [hz.2]
          have := mul_le_mul_of_nonneg_left this hkmax.le
          have hpi2 : kmax * (Real.pi / (2 * kmax)) = Real.pi / 2 := by field_simp [hkmax.ne']
          linarith [Real.pi_pos])
      (fun z hz => by
        refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
        · have : 0 ≤ kmax * (z - z_o) := mul_nonneg hkmax.le (sub_nonneg.mpr hz.1)
          linarith [Real.pi_pos]
        · have : z - z_o ≤ Real.pi / (2 * kmax) := by linarith [hz.2]
          have := mul_le_mul_of_nonneg_left this hkmax.le
          have hpi2 : kmax * (Real.pi / (2 * kmax)) = Real.pi / 2 := by field_simp [hkmax.ne']
          linarith)
    intro z hz
    refine ⟨(hcmp_sin.2.1 z hz).1, ?_⟩
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
    · have : 0 ≤ kmax * (z - z_o) := mul_nonneg hkmax.le (sub_nonneg.mpr hz.1)
      linarith [Real.pi_pos]
    · have : z - z_o ≤ Real.pi / (2 * kmax) := by linarith [hz.2]
      have := mul_le_mul_of_nonneg_left this hkmax.le
      have hpi2 : kmax * (Real.pi / (2 * kmax)) = Real.pi / 2 := by field_simp [hkmax.ne']
      linarith
  have hcos_int : ∀ n : ℕ, ∫ z in z_o..z0_sin, (Real.cos (kmax * (z - z_o))) ^ n =
      kmax⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ) ^ n := by
    intro n
    have hcomp1 := intervalIntegral.integral_comp_sub_right (f := fun t => (Real.cos (kmax * t)) ^ n)
      z_o (a := z_o) (b := z0_sin)
    have hcomp2 := intervalIntegral.integral_comp_mul_left (f := fun θ => (Real.cos θ) ^ n)
      hkmax.ne' (a := (0 : ℝ)) (b := Real.pi / (2 * kmax))
    have hzb : z0_sin - z_o = Real.pi / (2 * kmax) := by simp [z0_sin]
    have hkm : kmax * (Real.pi / (2 * kmax)) = Real.pi / 2 := by field_simp [hkmax.ne']
    rw [sub_self, hzb] at hcomp1
    rw [mul_zero, hkm, smul_eq_mul] at hcomp2
    exact hcomp1.trans hcomp2
  rcases hstrict_point with ⟨z1, hz1_mem, hlt_z1⟩
  have hΦc_strict : Real.pi / 4 < kmax * ∫ z in z_o..zbar, (hbar' z) ^ 2 := by
    have hdiff_pos : 0 < ∫ z in z_o..z0_sin, ((hbar' z) ^ 2 - (Real.cos (kmax * (z - z_o))) ^ 2) := by
      refine intervalIntegral.integral_pos hz0_gt
        (((hhbar'_cont.mono (Icc_subset_Icc_right hbar_cmp.1)).pow 2).sub
          ((by fun_prop : Continuous fun z : ℝ => (Real.cos (kmax * (z - z_o))) ^ 2).continuousOn))
        (fun z hz => by
          have hc := hcos_le z ⟨hz.1.le, hz.2⟩
          nlinarith)
        ⟨z1, ⟨hz1_mem.1.le, hz1_mem.2.le⟩, by
          have hc := hcos_le z1 ⟨hz1_mem.1.le, hz1_mem.2.le⟩
          nlinarith⟩
    have i1 : IntervalIntegrable (fun z => (hbar' z) ^ 2) volume z_o z0_sin :=
      ((hhbar'_cont.mono (Icc_subset_Icc_right hbar_cmp.1)).pow 2).intervalIntegrable_of_Icc hz0_gt.le
    have i2 : IntervalIntegrable (fun z => (Real.cos (kmax * (z - z_o))) ^ 2) volume z_o z0_sin :=
      ((by fun_prop : Continuous fun z : ℝ => (Real.cos (kmax * (z - z_o))) ^ 2)).intervalIntegrable z_o z0_sin
    rw [intervalIntegral.integral_sub i1 i2, hcos_int 2, integral_cos_sq_half_pi] at hdiff_pos
    have htail : 0 ≤ ∫ z in z0_sin..zbar, (hbar' z) ^ 2 :=
      intervalIntegral.integral_nonneg hbar_cmp.1 fun _ _ => sq_nonneg _
    have i_tail : IntervalIntegrable (fun z => (hbar' z) ^ 2) volume z0_sin zbar :=
      ((hhbar'_cont.mono (Icc_subset_Icc_left hz0_gt.le)).pow 2).intervalIntegrable_of_Icc hbar_cmp.1
    have hsum := intervalIntegral.integral_add_adjacent_intervals i1 i_tail
    have hlt_int : Real.pi / (4 * kmax) < ∫ z in z_o..zbar, (hbar' z) ^ 2 := by
      have : kmax⁻¹ * (Real.pi / 4) = Real.pi / (4 * kmax) := by field_simp [hkmax.ne']
      linarith
    have hm := mul_lt_mul_of_pos_left hlt_int hkmax
    have hcancel : kmax * (Real.pi / (4 * kmax)) = Real.pi / 4 := by field_simp [hkmax.ne']
    linarith
  have hΦs_strict : 5 * Real.pi / 128 < (5 * kmax / 24) * ∫ z in z_o..zbar, (hbar' z) ^ 4 := by
    have hdiff_pos : 0 < ∫ z in z_o..z0_sin, ((hbar' z) ^ 4 - (Real.cos (kmax * (z - z_o))) ^ 4) := by
      refine intervalIntegral.integral_pos hz0_gt
        (((hhbar'_cont.mono (Icc_subset_Icc_right hbar_cmp.1)).pow 4).sub
          ((by fun_prop : Continuous fun z : ℝ => (Real.cos (kmax * (z - z_o))) ^ 4).continuousOn))
        (fun z hz => by
          have hc := hcos_le z ⟨hz.1.le, hz.2⟩
          have h2 : (Real.cos (kmax * (z - z_o))) ^ 2 ≤ (hbar' z) ^ 2 := by nlinarith
          nlinarith [sq_nonneg (hbar' z), sq_nonneg (Real.cos (kmax * (z - z_o)))])
        ⟨z1, ⟨hz1_mem.1.le, hz1_mem.2.le⟩, by
          have hc := hcos_le z1 ⟨hz1_mem.1.le, hz1_mem.2.le⟩
          have h2 : (Real.cos (kmax * (z1 - z_o))) ^ 2 < (hbar' z1) ^ 2 := by nlinarith
          have hp : 0 < (hbar' z1) ^ 2 + (Real.cos (kmax * (z1 - z_o))) ^ 2 := by nlinarith
          nlinarith⟩
    have i1 : IntervalIntegrable (fun z => (hbar' z) ^ 4) volume z_o z0_sin :=
      ((hhbar'_cont.mono (Icc_subset_Icc_right hbar_cmp.1)).pow 4).intervalIntegrable_of_Icc hz0_gt.le
    have i2 : IntervalIntegrable (fun z => (Real.cos (kmax * (z - z_o))) ^ 4) volume z_o z0_sin :=
      ((by fun_prop : Continuous fun z : ℝ => (Real.cos (kmax * (z - z_o))) ^ 4)).intervalIntegrable z_o z0_sin
    rw [intervalIntegral.integral_sub i1 i2, hcos_int 4, integral_cos_fourth_half_pi] at hdiff_pos
    have htail : 0 ≤ ∫ z in z0_sin..zbar, (hbar' z) ^ 4 :=
      intervalIntegral.integral_nonneg hbar_cmp.1 fun _ _ => by positivity
    have i_tail : IntervalIntegrable (fun z => (hbar' z) ^ 4) volume z0_sin zbar :=
      ((hhbar'_cont.mono (Icc_subset_Icc_left hz0_gt.le)).pow 4).intervalIntegrable_of_Icc hbar_cmp.1
    have hsum := intervalIntegral.integral_add_adjacent_intervals i1 i_tail
    have hlt_int : 3 * Real.pi / (16 * kmax) < ∫ z in z_o..zbar, (hbar' z) ^ 4 := by
      have : kmax⁻¹ * (3 * Real.pi / 16) = 3 * Real.pi / (16 * kmax) := by field_simp [hkmax.ne']
      linarith
    have hm := mul_lt_mul_of_pos_left hlt_int (by positivity : 0 < 5 * kmax / 24)
    have hcancel : 5 * kmax / 24 * (3 * Real.pi / (16 * kmax)) = 5 * Real.pi / 128 := by
      field_simp [hkmax.ne']; ring
    linarith
  -- 3. Compare h against hbar on [z_o, zbar]
  have hsub_bar : Icc z_o zbar ⊆ Icc z_o z_i := Icc_subset_Icc_right hz_le
  have hcmp := law1_sturm_picone_comparison hzbar
    (fun z hz => hh z (hsub_bar hz)) (fun z hz => hh' z (hsub_bar hz))
    hhbar hhbar' (fun z hz => hode z (hsub_bar hz)) hode_bar
    (hκ_cont.mono hsub_bar) hramp_cont (hh'_cont.mono hsub_bar) hhbar'_cont
    (fun z hz => hramp z (hsub_bar hz)) hzo h'zo hbar_zo hbar'_zo hbar_pos hbar'_nonneg
  have hCc_ge : (kmax * ∫ z in z_o..zbar, (hbar' z) ^ 2) / kmax ≤ CcRound κ h z_o z_i := by
    rw [mul_div_cancel_left₀ _ hkmax.ne',
        law1_Cc_eq_integral_h'_sq hzi hh hh' hode hκ_cont hh'_cont hzo hzi0]
    have h2 := hcmp.2.2 2 (by norm_num); simp only [Real.rpow_two] at h2
    have i1 : IntervalIntegrable (fun z => (h' z) ^ 2) volume z_o zbar :=
      ((hh'_cont.mono hsub_bar).pow 2).intervalIntegrable_of_Icc hzbar.le
    have i2 : IntervalIntegrable (fun z => (h' z) ^ 2) volume zbar z_i :=
      ((hh'_cont.mono (Icc_subset_Icc_left hzbar.le)).pow 2).intervalIntegrable_of_Icc hz_le
    have htail : 0 ≤ ∫ z in zbar..z_i, (h' z) ^ 2 :=
      intervalIntegral.integral_nonneg hz_le fun _ _ => sq_nonneg _
    linarith [intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have hCs_ge : ((5 * kmax / 24) * ∫ z in z_o..zbar, (hbar' z) ^ 4) / kmax ≤ CsRound κ κ'' h h' z_o z_i := by
    have hcancel : (5 * kmax / 24) * (∫ z in z_o..zbar, (hbar' z) ^ 4) / kmax =
        (5 / 24 : ℝ) * ∫ z in z_o..zbar, (hbar' z) ^ 4 := by field_simp [hkmax.ne']
    rw [hcancel]
    have h4 := hcmp.2.2 4 (by norm_num)
    simp only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h4
    have i1 : IntervalIntegrable (fun z => (h' z) ^ 4) volume z_o zbar :=
      ((hh'_cont.mono hsub_bar).pow 4).intervalIntegrable_of_Icc hzbar.le
    have i2 : IntervalIntegrable (fun z => (h' z) ^ 4) volume zbar z_i :=
      ((hh'_cont.mono (Icc_subset_Icc_left hzbar.le)).pow 4).intervalIntegrable_of_Icc hz_le
    have htail : 0 ≤ ∫ z in zbar..z_i, (h' z) ^ 4 :=
      intervalIntegral.integral_nonneg hz_le fun _ _ => by positivity
    have h4_full : ∫ z in z_o..zbar, (hbar' z) ^ 4 ≤ ∫ z in z_o..z_i, (h' z) ^ 4 := by
      linarith [intervalIntegral.integral_add_adjacent_intervals i1 i2]
    -- Use b = 1/4 in law1_Cs_family_identity: Cs ≥ (5/8) * (1/3) ∫ (h')^4 = (5/24) ∫ (h')^4
    have hCs_eq := law1_Cs_family_identity hzi (1 / 4) hh hh' hκ hκ' hode hκ'_cont hκ''_cont hh'_cont hzo hzi0
    have hid4 := law1_integral_h'_fourth_identity hzi hh hh' hode hκ_cont hh'_cont hzo hzi0
    have hh_cont : ContinuousOn h (Icc z_o z_i) := fun z hz => (hh z hz).continuousAt.continuousWithinAt
    have iA : IntervalIntegrable
        (fun z => (5 / 8 : ℝ) * ((κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2)) volume z_o z_i :=
      ((((hκ_cont.pow 2).mul (hh_cont.pow 2)).mul (hh'_cont.pow 2)).const_mul (5 / 8 : ℝ)).intervalIntegrable_of_Icc hzi.le
    have iFull : IntervalIntegrable (CsFamilyIntegrand (1 / 4) κ κ' h h') volume z_o z_i := by
      have hc : ContinuousOn (CsFamilyIntegrand (1 / 4) κ κ' h h') (Icc z_o z_i) := by
        unfold CsFamilyIntegrand
        exact ((((((hκ'_cont.mul hh_cont).add
            ((hκ_cont.const_mul (2 - 2 * (1 / 4 : ℝ))).mul hh'_cont)).pow 2).const_mul (1 / 2 : ℝ)).mul
            (hh_cont.pow 2)).add
          ((((hκ_cont.pow 2).const_mul (1 / 2 + (1 / 4 : ℝ) - 2 * (1 / 4 : ℝ) ^ 2)).mul (hh_cont.pow 2)).mul
            (hh'_cont.pow 2))).add
          (((hκ_cont.pow 4).const_mul (1 / 2 + (1 / 4 : ℝ))).mul (hh_cont.pow 4))
      exact hc.intervalIntegrable_of_Icc hzi.le
    have hdrop : ∫ z in z_o..z_i, (5 / 8 : ℝ) * ((κ z) ^ 2 * (h z) ^ 2 * (h' z) ^ 2) ≤
        ∫ z in z_o..z_i, CsFamilyIntegrand (1 / 4) κ κ' h h' z := by
      refine intervalIntegral.integral_mono_on hzi.le iA iFull fun z _ => ?_
      unfold CsFamilyIntegrand
      have h1 : 0 ≤ (1 / 2 : ℝ) * (κ' z * h z + (2 - 2 * (1 / 4 : ℝ)) * κ z * h' z) ^ 2 * (h z) ^ 2 := by
        positivity
      have h2 : 0 ≤ (1 / 2 + (1 / 4 : ℝ)) * (κ z) ^ 4 * (h z) ^ 4 := by positivity
      linarith
    rw [intervalIntegral.integral_const_mul, hid4, ← hCs_eq] at hdrop
    linarith
  exact ⟨hramp, hz_le, hΦc_strict, hΦs_strict, hCc_ge, hCs_ge⟩

/-- Theorem 3.1(iv), exact large-bore scaling (`η = 0`, `Λ ≥ c_g s_1²`). -/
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
      γ_s * Real.sqrt (boreRigidity kmax R / cg)) := by
  dsimp only
  set α := Real.sqrt (cg * kmax / R)
  have hα : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hsub : ∀ n : ℕ, ∫ z in z_o..(z_o + s1 / α), (y' (α * (z - z_o))) ^ n =
      α⁻¹ * ∫ s in (0 : ℝ)..s1, (y' s) ^ n := by
    intro n
    have h1 := intervalIntegral.integral_comp_sub_right (f := fun t => (y' (α * t)) ^ n) z_o
      (a := z_o) (b := z_o + s1 / α)
    have h2 := intervalIntegral.integral_comp_mul_left (f := fun s => (y' s) ^ n) hα.ne'
      (a := (0 : ℝ)) (b := s1 / α)
    rw [sub_self, add_sub_cancel_left] at h1
    rw [mul_zero, mul_div_cancel₀ _ hα.ne', smul_eq_mul] at h2
    exact h1.trans h2
  have hratio : kmax * α⁻¹ = Real.sqrt (boreRigidity kmax R / cg) := by
    unfold boreRigidity
    have hsq : (kmax * α⁻¹) ^ 2 = kmax * R / cg := by
      rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
      field_simp [hcg.ne', hkmax.ne', hR.ne']
    rw [← Real.sqrt_sq (by positivity : 0 ≤ kmax * α⁻¹), hsq]
  constructor
  · rw [hsub 2, ← mul_assoc, hratio, mul_comm]
  · rw [hsub 4]
    calc (5 * kmax / 24) * (α⁻¹ * ∫ s in (0 : ℝ)..s1, (y' s) ^ 4)
        = (5 / 24 : ℝ) * (∫ s in (0 : ℝ)..s1, (y' s) ^ 4) * (kmax * α⁻¹) := by ring
      _ = (5 / 24 : ℝ) * (∫ s in (0 : ℝ)..s1, (y' s) ^ 4) * Real.sqrt (boreRigidity kmax R / cg) := by
          rw [hratio]

/-! ### Part (v): Closed-Form 3D Clear-Bore Excesses for Immersed Unipolar Lenses -/

/-- Theorem 3.1(v), Eq. `eq:harnack_tretner` (finite imaging). -/
theorem law1_harnack_tretner_finite_image
    {z_o z_i j01 R : ℝ} (hzi : z_o < z_i) (hj01 : 0 < j01) (hR : 0 < R)
    {κ κ' h h' h'' : ℝ → ℝ}
    (hh : ∀ z ∈ Icc z_o z_i, HasDerivAt h (h' z) z)
    (hh' : ∀ z ∈ Icc z_o z_i, HasDerivAt h' (h'' z) z)
    (hκ : ∀ z ∈ Icc z_o z_i, HasDerivAt κ (κ' z) z)
    (hode : ∀ z ∈ Icc z_o z_i, h'' z + (κ z) ^ 2 * h z = 0)
    (hκ'_cont : ContinuousOn κ' (Icc z_o z_i))
    (hHarnack : ∀ z ∈ Icc z_o z_i, |κ' z| ≤ (j01 / R) * |κ z|)
    (hzo : h z_o = 0) (h'zo : h' z_o = 1) (hzi0 : h z_i = 0) :
    |1 - (h' z_i) ^ 2| ≤ (2 * j01 / R) * CcRound κ h z_o z_i := by
  have hh_cont : ContinuousOn h (Icc z_o z_i) := fun z hz => (hh z hz).continuousAt.continuousWithinAt
  have hκ_cont : ContinuousOn κ (Icc z_o z_i) := fun z hz => (hκ z hz).continuousAt.continuousWithinAt
  set D := fun z => (h' z) ^ 2 + (κ z) ^ 2 * (h z) ^ 2
  have hD_deriv : ∀ z ∈ Set.uIcc z_o z_i, HasDerivAt D (2 * κ z * κ' z * (h z) ^ 2) z := by
    intro z hz
    rw [Set.uIcc_of_le hzi.le] at hz
    have h1 := ((hh' z hz).pow 2).add (((hκ z hz).pow 2).mul ((hh z hz).pow 2))
    have hh'' : h'' z = -(κ z) ^ 2 * h z := by linarith [hode z hz]
    convert h1 using 1
    simp only [Pi.pow_apply]
    rw [hh'']; push_cast; ring
  have iD' : IntervalIntegrable (fun z => 2 * κ z * κ' z * (h z) ^ 2) volume z_o z_i :=
    (((hκ_cont.const_mul 2).mul hκ'_cont).mul (hh_cont.pow 2)).intervalIntegrable_of_Icc hzi.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hD_deriv iD'
  have hDzo : D z_o = 1 := by simp [D, hzo, h'zo]
  have hDzi : D z_i = (h' z_i) ^ 2 := by simp [D, hzi0]
  rw [hDzo, hDzi] at hftc
  have habs_eq : |1 - (h' z_i) ^ 2| = |∫ z in z_o..z_i, 2 * κ z * κ' z * (h z) ^ 2| := by
    rw [hftc, abs_sub_comm]
  rw [habs_eq]
  refine le_trans (intervalIntegral.abs_integral_le_integral_abs hzi.le) ?_
  unfold CcRound
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hzi.le iD'.abs
    ((((hκ_cont.pow 2).mul (hh_cont.pow 2)).const_mul (2 * j01 / R)).intervalIntegrable_of_Icc hzi.le)
    fun z hz => ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (sq_nonneg (h z))]
  have h1 := mul_le_mul_of_nonneg_left (hHarnack z hz) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg (κ z)))
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (h z))
  refine le_trans h2 (le_of_eq ?_)
  rw [show 2 * |κ z| * (j01 / R * |κ z|) * h z ^ 2 = 2 * j01 / R * (|κ z| ^ 2 * h z ^ 2) by ring, sq_abs]

/-- Theorem 3.1(v), Eq. `eq:harnack_tretner` (collimation limit `|M| = ∞`). -/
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
    R / (2 * j01) ≤ Cc := by
  have hfin : ∀ Z, z_o ≤ Z →
      1 - ((h' Z) ^ 2 + (κ Z) ^ 2 * (h Z) ^ 2) ≤ (2 * j01 / R) * CcRound κ h z_o Z := by
    intro Z hZ
    have hsub : Icc z_o Z ⊆ Ici z_o := fun _ hz => hz.1
    have hh_cont : ContinuousOn h (Icc z_o Z) := fun z hz => (hh z hz.1).continuousAt.continuousWithinAt
    have hκ_cont : ContinuousOn κ (Icc z_o Z) := fun z hz => (hκ z hz.1).continuousAt.continuousWithinAt
    set D := fun z => (h' z) ^ 2 + (κ z) ^ 2 * (h z) ^ 2
    have hD_deriv : ∀ z ∈ Set.uIcc z_o Z, HasDerivAt D (2 * κ z * κ' z * (h z) ^ 2) z := by
      intro z hz
      rw [Set.uIcc_of_le hZ] at hz
      have h1 := ((hh' z hz.1).pow 2).add (((hκ z hz.1).pow 2).mul ((hh z hz.1).pow 2))
      have hh'' : h'' z = -(κ z) ^ 2 * h z := by linarith [hode z hz.1]
      convert h1 using 1
      simp only [Pi.pow_apply]
      rw [hh'']; push_cast; ring
    have iD' : IntervalIntegrable (fun z => 2 * κ z * κ' z * (h z) ^ 2) volume z_o Z :=
      (((hκ_cont.const_mul 2).mul (hκ'_cont.mono hsub)).mul (hh_cont.pow 2)).intervalIntegrable_of_Icc hZ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hD_deriv iD'
    have hDzo : D z_o = 1 := by simp [D, hzo, h'zo]
    have h1 : 1 - D Z ≤ |∫ z in z_o..Z, 2 * κ z * κ' z * (h z) ^ 2| := by
      rw [hftc, hDzo]; linarith [neg_le_abs (D Z - 1)]
    refine le_trans h1 (le_trans (intervalIntegral.abs_integral_le_integral_abs hZ) ?_)
    unfold CcRound
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hZ iD'.abs
      ((((hκ_cont.pow 2).mul (hh_cont.pow 2)).const_mul (2 * j01 / R)).intervalIntegrable_of_Icc hZ)
      fun z hz => ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (sq_nonneg (h z))]
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hHarnack z hz.1) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg (κ z))))
      (sq_nonneg (h z))
    refine le_trans hm (le_of_eq ?_)
    rw [show 2 * |κ z| * (j01 / R * |κ z|) * h z ^ 2 = 2 * j01 / R * (|κ z| ^ 2 * h z ^ 2) by ring, sq_abs]
  have hlhs_t : Tendsto (fun Z => 1 - ((h' Z) ^ 2 + (κ Z) ^ 2 * (h Z) ^ 2)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hD_tendsto
  have hrhs_t : Tendsto (fun Z => (2 * j01 / R) * CcRound κ h z_o Z) atTop (𝓝 ((2 * j01 / R) * Cc)) :=
    hCc_tendsto.const_mul (2 * j01 / R)
  have hlim : 1 ≤ (2 * j01 / R) * Cc :=
    le_of_tendsto_of_tendsto hlhs_t hrhs_t (eventually_ge_atTop z_o |>.mono hfin)
  rw [div_le_iff₀ (by positivity)]
  have hm := mul_le_mul_of_nonneg_right hlim hR.le
  have hrew : 2 * j01 / R * Cc * R = Cc * (2 * j01) := by field_simp [hR.ne']
  linarith

/-- Theorem 3.1(v), Eqs. `eq:imm_excess` and `eq:imm_Cs`: monotone immersed unipolar collimation,
with `Cc = lim_{Z → ∞} CcRound κ h z_o Z` and `Cs = lim_{Z → ∞} CsRound κ κ'' h h' z_o Z`
proved directly from the collimation boundary-decay conditions. -/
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
    (phiCsImm Λ j01 / kmax ≤ Cs) := by
  dsimp only
  have hκ_cont : ContinuousOn κ (Ici z_o) := fun z hz => (hκ z hz).continuousAt.continuousWithinAt
  have hCc_ge : ∀ Z, z_o ≤ Z → ∫ z in z_o..Z, (h' z) ^ 2 ≤ Cc :=
    law1_collimation_Cc_ge hh hh' hκ_cont hode hzo hCc_tendsto hbd_c
  have hCs_ge : ∀ Z, z_o ≤ Z → (5 / 24 : ℝ) * ∫ z in z_o..Z, (h' z) ^ 4 ≤ Cs :=
    law1_collimation_Cs_fourth_ge hh hh' hκ hκ' hode hκ'_cont hκ''_cont hzo hCs_tendsto hbd_s1 hbd_s2 hbd_s3
  set Λ := boreRigidity kmax R
  have hΛ : 0 < Λ := mul_pos hkmax hR
  -- 1. Strict excess Φ_imm(Λ) > π / 4
  have hphi_gt : Real.pi / 4 < phiImm Λ j01 := by
    unfold phiImm thetaC
    set t := Λ / (2 * j01)
    have ht : 0 < t := by positivity
    have hinv : 2 * j01 / Λ = t⁻¹ := by simp only [t, inv_div]
    rw [hinv, Real.arctan_inv_of_pos ht]
    have hatan_lt : Real.arctan t < t := by
      -- For t > 0, (t - arctan t)' = 1 - 1/(1 + t^2) = t^2/(1 + t^2) > 0 on (0, t)
      have hderiv : ∀ x ∈ Icc (0 : ℝ) t, HasDerivAt (fun u => u - Real.arctan u) (x ^ 2 / (1 + x ^ 2)) x := by
        intro x _
        have h1 : HasDerivAt (fun u : ℝ => u - Real.arctan u) (1 - 1 / (1 + x ^ 2)) x :=
          (hasDerivAt_id' x).sub (Real.hasDerivAt_arctan x)
        have hval : 1 - 1 / (1 + x ^ 2) = x ^ 2 / (1 + x ^ 2) := by
          have hden : 1 + x ^ 2 ≠ 0 := by positivity
          field_simp [hden]; ring
        rwa [hval] at h1
      have hcont_rat : Continuous (fun x : ℝ => x ^ 2 / (1 + x ^ 2)) :=
        (continuous_pow 2).div (continuous_const.add (continuous_pow 2)) fun x => by positivity
      have hpos : 0 < ∫ x in (0 : ℝ)..t, x ^ 2 / (1 + x ^ 2) := by
        refine intervalIntegral.integral_pos ht hcont_rat.continuousOn
          (fun x _ => by positivity) ⟨t, right_mem_Icc.mpr ht.le, by positivity⟩
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hderiv x (by rwa [Set.uIcc_of_le ht.le] at hx))
        (hcont_rat.intervalIntegrable 0 t)
      simp only [Real.arctan_zero, sub_zero] at hftc
      linarith
    have hrew : Λ / (4 * j01) = t / 2 := by simp only [t]; ring
    linarith
  -- 2. Harnack exponential lower bound κ(s) ≥ κ(z) exp(-j01 (s - z) / R) for s ≥ z ≥ z_o
  have hκ_exp : ∀ z s, z_o ≤ z → z ≤ s → κ z * Real.exp (-(j01 / R) * (s - z)) ≤ κ s := by
    intro z s hz hzs
    set φ := fun t => κ t * Real.exp ((j01 / R) * (t - z))
    have hφ_mono : MonotoneOn φ (Icc z s) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc z s)
      · exact fun t ht =>
          ((hκ t (le_trans hz ht.1)).continuousAt.mul
            ((by fun_prop : Continuous fun x : ℝ => Real.exp ((j01 / R) * (x - z))).continuousAt)).continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact ((hκ t (le_trans hz ht.1.le)).mul
          ((((hasDerivAt_id t).sub_const z).const_mul (j01 / R)).exp)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have htz : z_o ≤ t := le_trans hz ht.1.le
        have hd : HasDerivAt φ ((κ' t + (j01 / R) * κ t) * Real.exp ((j01 / R) * (t - z))) t := by
          have hlin : HasDerivAt (fun x : ℝ => (j01 / R) * (x - z)) (j01 / R) t := by
            simpa using ((hasDerivAt_id t).sub_const z).const_mul (j01 / R)
          have h1 := (hκ t htz).mul hlin.exp
          have hval : κ' t * Real.exp ((j01 / R) * (t - z)) +
              κ t * (Real.exp ((j01 / R) * (t - z)) * (j01 / R)) =
              (κ' t + (j01 / R) * κ t) * Real.exp ((j01 / R) * (t - z)) := by ring
          rwa [hval] at h1
        rw [hd.deriv]
        have hb := (abs_le.mp (hHarnack t htz)).1
        exact mul_nonneg (by linarith) (Real.exp_pos _).le
    have hle := hφ_mono (left_mem_Icc.mpr hzs) (right_mem_Icc.mpr hzs) hzs
    simp only [φ, sub_self, mul_zero, Real.exp_zero, mul_one] at hle
    have hm := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(j01 / R) * (s - z))).le
    have hcancel : Real.exp ((j01 / R) * (s - z)) * Real.exp (-(j01 / R) * (s - z)) = 1 := by
      rw [← Real.exp_add]; simp
    linarith [show κ s * Real.exp ((j01 / R) * (s - z)) * Real.exp (-(j01 / R) * (s - z)) = κ s by
      rw [mul_assoc, hcancel, mul_one]]
  -- 3. Differential inequality -h''(z) ≤ (2 j01 / R) h'(z) and -h''(z) ≤ kmax² h(z)
  have hh_mono : MonotoneOn h (Ici z_o) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici z_o)
    · exact fun z hz => (hh z hz).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      exact (hh z hz.le).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      rw [(hh z hz.le).deriv]; exact (hh'_pos z hz.le).le
  have hh_nn : ∀ z, z_o ≤ z → 0 ≤ h z := fun z hz => by
    rw [← hzo]; exact hh_mono (le_refl z_o) hz hz
  have hdiff_harnack : ∀ z, z_o ≤ z → -(h'' z) ≤ (2 * j01 / R) * h' z := by
    intro z hz
    -- For every Z ≥ z, h'(z) - h'(Z) = ∫_z^Z κ(s)² h(s) ds ≥ κ(z)² h(z) * ∫_z^Z exp(-2 j01 (s - z) / R) ds
    have hfin : ∀ Z, z ≤ Z →
        (κ z) ^ 2 * h z * (R / (2 * j01) * (1 - Real.exp (-(2 * j01 / R) * (Z - z)))) ≤
          h' z - h' Z := by
      intro Z hZ
      have hκ_c : ContinuousOn κ (Icc z Z) := fun s hs => (hκ s (le_trans hz hs.1)).continuousAt.continuousWithinAt
      have hh_c : ContinuousOn h (Icc z Z) := fun s hs => (hh s (le_trans hz hs.1)).continuousAt.continuousWithinAt
      have hftc : ∫ s in z..Z, (κ s) ^ 2 * h s = h' z - h' Z := by
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t => -h' t) (f' := fun s => (κ s) ^ 2 * h s)
          (fun s hs => by
            rw [Set.uIcc_of_le hZ] at hs
            have hd := (hh' s (le_trans hz hs.1)).neg
            have heq : -h'' s = (κ s) ^ 2 * h s := by linarith [hode s (le_trans hz hs.1)]
            rwa [heq] at hd)
          (((hκ_c.pow 2).mul hh_c).intervalIntegrable_of_Icc hZ)
        linarith
      rw [← hftc]
      have hexp_int : ∫ s in z..Z, Real.exp (-(2 * j01 / R) * (s - z)) =
          R / (2 * j01) * (1 - Real.exp (-(2 * j01 / R) * (Z - z))) := by
        have hF : ∀ s ∈ Set.uIcc z Z,
            HasDerivAt (fun t => -(R / (2 * j01)) * Real.exp (-(2 * j01 / R) * (t - z)))
              (Real.exp (-(2 * j01 / R) * (s - z))) s := by
          intro s _
          have hlin : HasDerivAt (fun t : ℝ => -(2 * j01 / R) * (t - z)) (-(2 * j01 / R)) s := by
            simpa using ((hasDerivAt_id s).sub_const z).const_mul (-(2 * j01 / R))
          have h1 := (hlin.exp).const_mul (-(R / (2 * j01)))
          have hval : -(R / (2 * j01)) * (Real.exp (-(2 * j01 / R) * (s - z)) * (-(2 * j01 / R))) =
              Real.exp (-(2 * j01 / R) * (s - z)) := by field_simp [hj01.ne', hR.ne']
          rwa [hval] at h1
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
          ((by fun_prop : Continuous fun s : ℝ => Real.exp (-(2 * j01 / R) * (s - z))).intervalIntegrable z Z)]
        simp; ring
      rw [← hexp_int, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hZ
        ((by fun_prop : Continuous fun s : ℝ => (κ z) ^ 2 * h z * Real.exp (-(2 * j01 / R) * (s - z))).intervalIntegrable z Z)
        (((hκ_c.pow 2).mul hh_c).intervalIntegrable_of_Icc hZ)
        fun s hs => ?_
      have hκ_ge := hκ_exp z s hz hs.1
      have hκ2_ge : (κ z) ^ 2 * Real.exp (-(2 * j01 / R) * (s - z)) ≤ (κ s) ^ 2 := by
        have hsq := pow_le_pow_left₀ (mul_nonneg (hκ_pos z hz).le (Real.exp_pos _).le) hκ_ge 2
        rw [mul_pow, ← Real.exp_natCast_mul] at hsq
        refine le_trans (le_of_eq ?_) hsq
        congr 2; push_cast; ring
      have hh_ge : h z ≤ h s := hh_mono hz (le_trans hz hs.1) hs.1
      have h1 := mul_le_mul hκ2_ge hh_ge (hh_nn z hz) (sq_nonneg (κ s))
      linarith [show (κ z) ^ 2 * Real.exp (-(2 * j01 / R) * (s - z)) * h z =
        (κ z) ^ 2 * h z * Real.exp (-(2 * j01 / R) * (s - z)) by ring]
    have hlhs_t : Tendsto (fun Z => (κ z) ^ 2 * h z * (R / (2 * j01) * (1 - Real.exp (-(2 * j01 / R) * (Z - z)))))
        atTop (𝓝 ((κ z) ^ 2 * h z * (R / (2 * j01) * (1 - 0)))) := by
      have hexp0 : Tendsto (fun Z => Real.exp (-(2 * j01 / R) * (Z - z))) atTop (𝓝 0) := by
        have hneg_inf : Tendsto (fun Z => -(2 * j01 / R) * (Z - z)) atTop atBot := by
          have h1 : Tendsto (fun Z : ℝ => Z - z) atTop atTop :=
            tendsto_id.atTop_add tendsto_const_nhds
          exact Tendsto.const_mul_atTop_of_neg (by positivity |> neg_lt_zero.mpr) h1
        exact Real.tendsto_exp_atBot.comp hneg_inf
      exact tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_const_nhds.sub hexp0))
    have hrhs_t : Tendsto (fun Z => h' z - h' Z) atTop (𝓝 (h' z - 0)) :=
      tendsto_const_nhds.sub hh'_tendsto
    have hlim := le_of_tendsto_of_tendsto hlhs_t hrhs_t (eventually_ge_atTop z |>.mono hfin)
    simp only [sub_zero, mul_one] at hlim
    have hode_z : -(h'' z) = (κ z) ^ 2 * h z := by linarith [hode z hz]
    rw [hode_z]
    have hm := mul_le_mul_of_nonneg_right hlim (by positivity : 0 ≤ 2 * j01 / R)
    have hcancel : (κ z) ^ 2 * h z * (R / (2 * j01)) * (2 * j01 / R) = (κ z) ^ 2 * h z := by
      field_simp [hj01.ne', hR.ne']
    linarith
  have hdiff_kmax : ∀ z, z_o ≤ z → -(h'' z) ≤ kmax ^ 2 * h z := fun z hz => by
    have hode_z : -(h'' z) = (κ z) ^ 2 * h z := by linarith [hode z hz]
    rw [hode_z]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hκ_pos z hz).le (hκ_le z hz) 2) (hh_nn z hz)
  -- 4. Piecewise barrier p_bar(u) on [0, h_max]
  set θc := thetaC Λ j01
  have hθc_pos : 0 < θc := by unfold θc thetaC; exact Real.arctan_pos.mpr (by positivity)
  have hθc_lt : θc < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hcos_θc : 0 < Real.cos θc := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθc_lt⟩
  have hsin_θc : 0 < Real.sin θc := Real.sin_pos_of_pos_of_lt_pi hθc_pos (by linarith [Real.pi_pos])
  have htan_θc : Real.tan θc = 2 * j01 / Λ := Real.tan_arctan _
  set hc := Real.sin θc / kmax
  set hmax := hc + (R / (2 * j01)) * Real.cos θc
  have hhc_pos : 0 < hc := div_pos hsin_θc hkmax
  have hhmax_gt : hc < hmax := by simp only [hmax]; linarith [mul_pos (div_pos hR (mul_pos two_pos hj01)) hcos_θc]
  set pbar := fun u => if u ≤ hc then Real.sqrt (1 - (kmax * u) ^ 2)
    else max 0 (Real.cos θc - (2 * j01 / R) * (u - hc))
  -- Pointwise domination h'(z) ≥ pbar(h(z)) for all z ≥ z_o!
  have hdom : ∀ z, z_o ≤ z → pbar (h z) ≤ h' z := by
    -- Circle barrier: (h'(z))^2 + kmax^2 (h(z))^2 ≥ 1 everywhere!
    have hcirc : ∀ z, z_o ≤ z → 1 ≤ (h' z) ^ 2 + kmax ^ 2 * (h z) ^ 2 := by
      intro z hz
      set E := fun t => (h' t) ^ 2 + kmax ^ 2 * (h t) ^ 2
      have hE_mono : MonotoneOn E (Icc z_o z) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc z_o z)
        · exact fun t ht => (((hh' t ht.1).continuousAt.pow 2).add
            (((hh t ht.1).continuousAt.pow 2).const_mul _)).continuousWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          exact (((hh' t ht.1.le).pow 2).add
            (((hh t ht.1.le).pow 2).const_mul _)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have hd : HasDerivAt E (2 * h' t * (h'' t + kmax ^ 2 * h t)) t := by
            have h1 := ((hh' t ht.1.le).pow 2).add (((hh t ht.1.le).pow 2).const_mul (kmax ^ 2))
            have hval : (2 : ℕ) * (h' t) ^ (2 - 1) * h'' t +
                kmax ^ 2 * ((2 : ℕ) * (h t) ^ (2 - 1) * h' t) =
                2 * h' t * (h'' t + kmax ^ 2 * h t) := by push_cast; ring
            rwa [hval] at h1
          rw [hd.deriv]
          exact mul_nonneg (mul_nonneg two_pos.le (hh'_pos t ht.1.le).le) (by linarith [hdiff_kmax t ht.1.le])
      have hle := hE_mono (left_mem_Icc.mpr hz) (right_mem_Icc.mpr hz) hz
      simpa [E, hzo, h'zo] using hle
    intro z hz
    simp only [pbar]
    split_ifs with hle_hc
    · have hc1 := hcirc z hz
      rw [Real.sqrt_le_left (hh'_pos z hz).le]
      have hsq : (kmax * h z) ^ 2 = kmax ^ 2 * (h z) ^ 2 := by ring
      linarith
    · push Not at hle_hc
      -- By IVT, there exists z_c ∈ (z_o, z) with h(z_c) = hc
      have hhc_mem : hc ∈ Icc (h z_o) (h z) := ⟨by rw [hzo]; exact hhc_pos.le, hle_hc.le⟩
      have hh_c : ContinuousOn h (Icc z_o z) := fun t ht => (hh t ht.1).continuousAt.continuousWithinAt
      obtain ⟨zc, hzc_mem, hzc_eq⟩ := intermediate_value_Icc hz hh_c hhc_mem
      -- At zc, h'(zc) ≥ √(1 - (kmax hc)^2) = cos θc
      have hh'_zc : Real.cos θc ≤ h' zc := by
        have hc1 := hcirc zc hzc_mem.1
        rw [hzc_eq] at hc1
        have hkm : kmax ^ 2 * hc ^ 2 = (Real.sin θc) ^ 2 := by
          simp only [hc]; field_simp [hkmax.ne']
        have hsc := Real.sin_sq_add_cos_sq θc
        nlinarith [hh'_pos zc hzc_mem.1, hcos_θc]
      -- On [zc, z], d/dt (h'(t) + (2 j01 / R) h(t)) = h''(t) + (2 j01 / R) h'(t) ≥ 0!
      have hlin_mono : MonotoneOn (fun t => h' t + (2 * j01 / R) * h t) (Icc zc z) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc zc z)
        · exact fun t ht => ((hh' t (le_trans hzc_mem.1 ht.1)).continuousAt.add
            ((hh t (le_trans hzc_mem.1 ht.1)).continuousAt.const_mul _)).continuousWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          exact ((hh' t (le_trans hzc_mem.1 ht.1.le)).add
            ((hh t (le_trans hzc_mem.1 ht.1.le)).const_mul _)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have hd := (hh' t (le_trans hzc_mem.1 ht.1.le)).add
            ((hh t (le_trans hzc_mem.1 ht.1.le)).const_mul (2 * j01 / R))
          change 0 ≤ deriv (h' + fun y => 2 * j01 / R * h y) t
          rw [hd.deriv]
          linarith [hdiff_harnack t (le_trans hzc_mem.1 ht.1.le)]
      have hle_lin := hlin_mono (left_mem_Icc.mpr hzc_mem.2) (right_mem_Icc.mpr hzc_mem.2) hzc_mem.2
      dsimp only at hle_lin
      rw [hzc_eq] at hle_lin
      exact max_le (hh'_pos z hz).le (by linarith)
  -- 5. Show for every ε ∈ (0, hmax), ∃ Z ≥ z_o with h(Z) ≥ hmax - ε (otherwise h'(Z) stays ≥ δ > 0!)
  have hreach : ∀ u_t : ℝ, 0 < u_t → u_t < hmax → ∃ Z ≥ z_o, h Z = u_t := by
    intro u_t hu0 hut
    -- First show ∃ Z ≥ z_o, u_t ≤ h Z
    have hex : ∃ Z ≥ z_o, u_t ≤ h Z := by
      by_contra hno
      push Not at hno
      -- Then for all z ≥ z_o, h z < u_t < hmax, so pbar (h z) ≥ pbar u_t > 0!
      have hpbar_anti : ∀ u1 u2, 0 ≤ u1 → u1 ≤ u2 → u2 < hmax → pbar u2 ≤ pbar u1 := by
        intro u1 u2 hu1 h12 hu2
        simp only [pbar]
        split_ifs with c2 c1 c1
        · refine Real.sqrt_le_sqrt ?_
          have : kmax * u1 ≤ kmax * u2 := mul_le_mul_of_nonneg_left h12 hkmax.le
          nlinarith [mul_nonneg hkmax.le hu1]
        · linarith
        · have h1 : Real.cos θc ≤ Real.sqrt (1 - (kmax * u1) ^ 2) := by
            rw [Real.le_sqrt hcos_θc.le (by
              have : kmax * u1 ≤ Real.sin θc := by
                have := mul_le_mul_of_nonneg_left c1 hkmax.le
                have hkm : kmax * hc = Real.sin θc := by simp only [hc]; field_simp [hkmax.ne']
                linarith
              nlinarith [Real.sin_sq_add_cos_sq θc, mul_nonneg hkmax.le hu1])]
            have : kmax * u1 ≤ Real.sin θc := by
              have := mul_le_mul_of_nonneg_left c1 hkmax.le
              have hkm : kmax * hc = Real.sin θc := by simp only [hc]; field_simp [hkmax.ne']
              linarith
            nlinarith [Real.sin_sq_add_cos_sq θc, mul_nonneg hkmax.le hu1]
          have h2 : Real.cos θc - (2 * j01 / R) * (u2 - hc) ≤ Real.cos θc := by
            push Not at c2; nlinarith [div_pos (mul_pos two_pos hj01) hR]
          exact max_le (Real.sqrt_nonneg _) (le_trans h2 h1)
        · exact max_le_max_left 0 (by nlinarith [div_pos (mul_pos two_pos hj01) hR])
      have hpbar_pos : 0 < pbar u_t := by
        simp only [pbar]
        split_ifs with c
        · refine Real.sqrt_pos.mpr ?_
          have : kmax * u_t ≤ Real.sin θc := by
            have := mul_le_mul_of_nonneg_left c hkmax.le
            have hkm : kmax * hc = Real.sin θc := by simp only [hc]; field_simp [hkmax.ne']
            linarith
          nlinarith [Real.sin_sq_add_cos_sq θc, hcos_θc, mul_nonneg hkmax.le hu0.le]
        · refine lt_max_of_lt_right ?_
          have hsub : u_t - hc < R / (2 * j01) * Real.cos θc := by simp only [hmax] at hut; linarith
          have hm := mul_lt_mul_of_pos_left hsub (div_pos (mul_pos two_pos hj01) hR)
          have hcancel : 2 * j01 / R * (R / (2 * j01) * Real.cos θc) = Real.cos θc := by
            field_simp [hj01.ne', hR.ne']
          linarith
      -- Since h'(z) ≥ pbar(h z) ≥ pbar u_t > 0 for all z ≥ z_o, contradicts hh'_tendsto!
      have hev := (tendsto_order.mp hh'_tendsto).2 (pbar u_t) hpbar_pos
      rcases eventually_atTop.mp hev with ⟨Z0, hZ0⟩
      set Z := max z_o Z0
      have hge_zo : z_o ≤ Z := le_max_left _ _
      have hlt_ut : h Z < u_t := hno Z hge_zo
      have hle_p : pbar u_t ≤ pbar (h Z) := hpbar_anti (h Z) u_t (hh_nn Z hge_zo) hlt_ut.le hut
      have hle_h' : pbar u_t ≤ h' Z := le_trans hle_p (hdom Z hge_zo)
      linarith [hZ0 Z (le_max_right _ _)]
    rcases hex with ⟨Z1, hZ1_ge, hZ1_le⟩
    have hh_c : ContinuousOn h (Icc z_o Z1) := fun t ht => (hh t ht.1).continuousAt.continuousWithinAt
    obtain ⟨Z, hZ_mem, hZ_eq⟩ := intermediate_value_Icc hZ1_ge hh_c ⟨by rw [hzo]; exact hu0.le, hZ1_le⟩
    exact ⟨Z, hZ_mem.1, hZ_eq⟩
  -- 6. Evaluate ∫_0^{hmax} pbar(u) du = Φ_imm(Λ) / kmax and (5/24) ∫_0^{hmax} pbar(u)^3 du = Φ_{s,imm}(Λ) / kmax
  have hpbar_cont : ContinuousOn pbar (Icc 0 hmax) := by
    have h1 : ContinuousOn (fun u => Real.sqrt (1 - (kmax * u) ^ 2)) (Icc 0 hc) := by
      fun_prop
    have h2 : ContinuousOn (fun u => max 0 (Real.cos θc - (2 * j01 / R) * (u - hc))) (Icc hc hmax) := by
      fun_prop
    have hglue : Real.sqrt (1 - (kmax * hc) ^ 2) = max 0 (Real.cos θc - (2 * j01 / R) * (hc - hc)) := by
      have hkm : (kmax * hc) ^ 2 = (Real.sin θc) ^ 2 := by
        simp only [hc]; field_simp [hkmax.ne']
      rw [hkm, sub_self, mul_zero, sub_zero, max_eq_right hcos_θc.le,
          show 1 - (Real.sin θc) ^ 2 = (Real.cos θc) ^ 2 by linarith [Real.sin_sq_add_cos_sq θc],
          Real.sqrt_sq hcos_θc.le]
    intro u hu
    by_cases hlt : u < hc
    · have hev : pbar =ᶠ[𝓝[Icc 0 hmax] u] fun t => Real.sqrt (1 - (kmax * t) ^ 2) := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with t ht
        simp [pbar, ht.le]
      exact (ContinuousWithinAt.congr_of_eventuallyEq
        ((h1 u ⟨hu.1, hlt.le⟩).mono_of_mem_nhdsWithin (by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with t ht1 ht2
          exact ⟨ht1.1, ht2.le⟩)) hev (by simp [pbar, hlt.le]))
    · by_cases hgt : hc < u
      · have hev : pbar =ᶠ[𝓝[Icc 0 hmax] u] fun t => max 0 (Real.cos θc - (2 * j01 / R) * (t - hc)) := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with t ht
          simp [pbar, not_le.mpr ht]
        exact (ContinuousWithinAt.congr_of_eventuallyEq
          ((h2 u ⟨hgt.le, hu.2⟩).mono_of_mem_nhdsWithin (by
            filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with t ht1 ht2
            exact ⟨ht2.le, ht1.2⟩)) hev (by simp [pbar, not_le.mpr hgt]))
      · have heq : u = hc := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        subst heq
        -- Direct ε-δ from h1 and h2 sharing value at hc!
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        rcases Metric.continuousWithinAt_iff.mp (h1 hc ⟨hhc_pos.le, le_rfl⟩) ε hε with ⟨δ1, hδ1, h1'⟩
        rcases Metric.continuousWithinAt_iff.mp (h2 hc ⟨le_rfl, hhmax_gt.le⟩) ε hε with ⟨δ2, hδ2, h2'⟩
        refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun t ht hdist => ?_⟩
        by_cases htc : t ≤ hc
        · simp only [pbar, if_pos htc, if_pos le_rfl]
          exact h1' ⟨ht.1, htc⟩ (lt_of_lt_of_le hdist (min_le_left _ _))
        · simp only [pbar, if_neg htc, if_pos le_rfl, hglue]
          exact h2' ⟨(not_le.mp htc).le, ht.2⟩ (lt_of_lt_of_le hdist (min_le_right _ _))
  have hint_pbar_le : ∀ n : ℕ, 1 ≤ n →
      ∀ Z, z_o ≤ Z → h Z ≤ hmax →
        ∫ u in (0 : ℝ)..(h Z), (pbar u) ^ n ≤ ∫ z in z_o..Z, (h' z) ^ (n + 1) := by
    intro n _ Z hZ hhZ
    have hcomp : ∫ z in z_o..Z, (pbar (h z)) ^ n * h' z = ∫ u in (0 : ℝ)..(h Z), (pbar u) ^ n := by
      rw [← hzo]
      refine intervalIntegral.integral_comp_mul_deriv'
        (f := h) (f' := h') (g := fun u => (pbar u) ^ n) (a := z_o) (b := Z)
        (fun z hz => by rw [Set.uIcc_of_le hZ] at hz; exact hh z hz.1)
        (fun z hz => by rw [Set.uIcc_of_le hZ] at hz; exact (hh' z hz.1).continuousAt.continuousWithinAt)
        ((hpbar_cont.pow n).mono fun u hu => by
          rcases hu with ⟨z, hz, rfl⟩
          rw [Set.uIcc_of_le hZ] at hz
          exact ⟨hh_nn z hz.1, le_trans (hh_mono hz.1 hZ hz.2) hhZ⟩)
    rw [← hcomp]
    have hh_c : ContinuousOn h (Icc z_o Z) := fun z hz => (hh z hz.1).continuousAt.continuousWithinAt
    have hh'_c : ContinuousOn h' (Icc z_o Z) := fun z hz => (hh' z hz.1).continuousAt.continuousWithinAt
    have hmaps : MapsTo h (Icc z_o Z) (Icc 0 hmax) := fun z hz =>
      ⟨hh_nn z hz.1, le_trans (hh_mono hz.1 hZ hz.2) hhZ⟩
    have iL : IntervalIntegrable (fun z => (pbar (h z)) ^ n * h' z) volume z_o Z :=
      (((hpbar_cont.pow n).comp hh_c hmaps).mul hh'_c).intervalIntegrable_of_Icc hZ
    have iR : IntervalIntegrable (fun z => (h' z) ^ (n + 1)) volume z_o Z :=
      (hh'_c.pow (n + 1)).intervalIntegrable_of_Icc hZ
    refine intervalIntegral.integral_mono_on hZ iL iR fun z hz => ?_
    rw [pow_succ]
    have hp_nn : 0 ≤ pbar (h z) := by
      simp only [pbar]; split_ifs
      · exact Real.sqrt_nonneg _
      · exact le_max_left _ _
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp_nn (hdom z hz.1) n) (hh'_pos z hz.1).le
  -- Pass u_t → hmax⁻ to bound Cc and Cs by ∫_0^{hmax} pbar and (5/24) ∫_0^{hmax} pbar^3
  have hCc_pbar : ∫ u in (0 : ℝ)..hmax, pbar u ≤ Cc := by
    have hcont_F : ContinuousOn (fun x => ∫ u in (0 : ℝ)..x, pbar u) (Icc 0 hmax) := by
      have hion : IntegrableOn pbar (Set.uIcc 0 hmax) volume := by
        rw [Set.uIcc_of_le (le_trans hhc_pos.le hhmax_gt.le)]
        exact hpbar_cont.integrableOn_Icc
      simpa [Set.uIcc_of_le (le_trans hhc_pos.le hhmax_gt.le)] using
        intervalIntegral.continuousOn_primitive_interval hion
    have ht : Tendsto (fun k : ℕ => hmax - hmax / (k + 2 : ℝ)) atTop (𝓝[Icc 0 hmax] hmax) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun k => ?_⟩
      · have h0 : Tendsto (fun k : ℕ => hmax / (k + 2 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub h0
      · have hk2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hpos : 0 < hmax := lt_trans hhc_pos hhmax_gt
        have hdiv_lt : hmax / ((k : ℝ) + 2) < hmax :=
          (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
        exact ⟨by linarith, by linarith [div_pos hpos (by linarith : (0 : ℝ) < (k : ℝ) + 2)]⟩
    have hcomp := (hcont_F hmax (right_mem_Icc.mpr (le_trans hhc_pos.le hhmax_gt.le))).tendsto.comp ht
    refine le_of_tendsto hcomp (Filter.Eventually.of_forall fun k => ?_)
    have hpos : 0 < hmax := lt_trans hhc_pos hhmax_gt
    have hk2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv_pos : 0 < hmax / ((k : ℝ) + 2) := div_pos hpos (by linarith)
    have hdiv_lt : hmax / ((k : ℝ) + 2) < hmax := (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
    obtain ⟨Z, hZ_ge, hZ_eq⟩ := hreach (hmax - hmax / ((k : ℝ) + 2)) (by linarith) (by linarith)
    have hle := hint_pbar_le 1 le_rfl Z hZ_ge (by linarith)
    simp only [pow_one, hZ_eq] at hle
    exact le_trans hle (hCc_ge Z hZ_ge)
  have hCs_pbar : (5 / 24 : ℝ) * ∫ u in (0 : ℝ)..hmax, (pbar u) ^ 3 ≤ Cs := by
    have hcont_F : ContinuousOn (fun x => (5 / 24 : ℝ) * ∫ u in (0 : ℝ)..x, (pbar u) ^ 3) (Icc 0 hmax) := by
      have hion : IntegrableOn (fun u => (pbar u) ^ 3) (Set.uIcc 0 hmax) volume := by
        rw [Set.uIcc_of_le (le_trans hhc_pos.le hhmax_gt.le)]
        exact (hpbar_cont.pow 3).integrableOn_Icc
      have hprim : ContinuousOn (fun x => ∫ u in (0 : ℝ)..x, (pbar u) ^ 3) (Icc 0 hmax) := by
        simpa [Set.uIcc_of_le (le_trans hhc_pos.le hhmax_gt.le)] using
          intervalIntegral.continuousOn_primitive_interval hion
      exact hprim.const_mul (5 / 24 : ℝ)
    have ht : Tendsto (fun k : ℕ => hmax - hmax / (k + 2 : ℝ)) atTop (𝓝[Icc 0 hmax] hmax) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun k => ?_⟩
      · have h0 : Tendsto (fun k : ℕ => hmax / (k + 2 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub h0
      · have hk2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hpos : 0 < hmax := lt_trans hhc_pos hhmax_gt
        have hdiv_lt : hmax / ((k : ℝ) + 2) < hmax :=
          (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
        exact ⟨by linarith, by linarith [div_pos hpos (by linarith : (0 : ℝ) < (k : ℝ) + 2)]⟩
    have hcomp := (hcont_F hmax (right_mem_Icc.mpr (le_trans hhc_pos.le hhmax_gt.le))).tendsto.comp ht
    refine le_of_tendsto hcomp (Filter.Eventually.of_forall fun k => ?_)
    have hpos : 0 < hmax := lt_trans hhc_pos hhmax_gt
    have hk2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv_pos : 0 < hmax / ((k : ℝ) + 2) := div_pos hpos (by linarith)
    have hdiv_lt : hmax / ((k : ℝ) + 2) < hmax := (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
    obtain ⟨Z, hZ_ge, hZ_eq⟩ := hreach (hmax - hmax / ((k : ℝ) + 2)) (by linarith) (by linarith)
    have hle := hint_pbar_le 3 (by norm_num) Z hZ_ge (by linarith)
    rw [hZ_eq] at hle
    exact le_trans (mul_le_mul_of_nonneg_left hle (by norm_num)) (hCs_ge Z hZ_ge)
  -- 7. Evaluate the exact closed-form integrals of pbar and pbar^3 on [0, hc] + [hc, hmax]!
  have hpbar_eval : ∫ u in (0 : ℝ)..hmax, pbar u = phiImm Λ j01 / kmax := by
    have i1 : IntervalIntegrable pbar volume 0 hc :=
      (hpbar_cont.mono (Icc_subset_Icc_right hhmax_gt.le)).intervalIntegrable_of_Icc hhc_pos.le
    have i2 : IntervalIntegrable pbar volume hc hmax :=
      (hpbar_cont.mono (Icc_subset_Icc_left hhc_pos.le)).intervalIntegrable_of_Icc hhmax_gt.le
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    have hleft : ∫ u in (0 : ℝ)..hc, pbar u =
        (1 / kmax) * (θc / 2 + Real.sin θc * Real.cos θc / 2) := by
      have heq : EqOn pbar (fun u => Real.sqrt (1 - (kmax * u) ^ 2)) (Set.uIcc 0 hc) := by
        intro u hu; rw [Set.uIcc_of_le hhc_pos.le] at hu; simp [pbar, hu.2]
      rw [intervalIntegral.integral_congr heq]
      -- Substitute u = sin θ / kmax, du = cos θ / kmax dθ
      have hsub : ∫ θ in (0 : ℝ)..θc,
          Real.sqrt (1 - (kmax * (Real.sin θ / kmax)) ^ 2) * (Real.cos θ / kmax) =
          ∫ u in (0 : ℝ)..hc, Real.sqrt (1 - (kmax * u) ^ 2) := by
        have := intervalIntegral.integral_comp_mul_deriv'
          (f := fun θ => Real.sin θ / kmax) (f' := fun θ => Real.cos θ / kmax)
          (g := fun u => Real.sqrt (1 - (kmax * u) ^ 2)) (a := (0 : ℝ)) (b := θc)
          (fun θ _ => (Real.hasDerivAt_sin θ).div_const kmax)
          ((by fun_prop : Continuous fun θ : ℝ => Real.cos θ / kmax).continuousOn)
          ((by fun_prop : Continuous fun u : ℝ => Real.sqrt (1 - (kmax * u) ^ 2)).continuousOn)
        simpa [Real.sin_zero, zero_div, hc] using this
      rw [← hsub]
      have hcongr2 : EqOn
          (fun θ => Real.sqrt (1 - (kmax * (Real.sin θ / kmax)) ^ 2) * (Real.cos θ / kmax))
          (fun θ => (1 / kmax) * (Real.cos θ) ^ 2) (Set.uIcc 0 θc) := by
        intro θ hθ
        rw [Set.uIcc_of_le hθc_pos.le] at hθ
        have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [hθ.1, Real.pi_pos], le_trans hθ.2 hθc_lt.le⟩
        have hkm : kmax * (Real.sin θ / kmax) = Real.sin θ := mul_div_cancel₀ _ hkmax.ne'
        dsimp only
        rw [hkm, show 1 - (Real.sin θ) ^ 2 = (Real.cos θ) ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
            Real.sqrt_sq hcos_nn]
        ring
      rw [intervalIntegral.integral_congr hcongr2, intervalIntegral.integral_const_mul]
      congr 1
      have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) θc,
          HasDerivAt (fun t => t / 2 + Real.sin t * Real.cos t / 2) ((Real.cos θ) ^ 2) θ := by
        intro θ _
        have h1 := ((hasDerivAt_id θ).div_const 2).add
          (((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).div_const 2)
        have hval : 1 / 2 + (Real.cos θ * Real.cos θ + Real.sin θ * -Real.sin θ) / 2 =
            (Real.cos θ) ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
        rwa [hval] at h1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((Real.continuous_cos.pow 2).intervalIntegrable 0 θc)]
      simp [Real.sin_zero]
    have hright : ∫ u in hc..hmax, pbar u = (R / (4 * j01)) * (Real.cos θc) ^ 2 := by
      have heq : EqOn pbar (fun u => Real.cos θc - (2 * j01 / R) * (u - hc)) (Set.uIcc hc hmax) := by
        intro u hu
        rw [Set.uIcc_of_le hhmax_gt.le] at hu
        have hnn : 0 ≤ Real.cos θc - (2 * j01 / R) * (u - hc) := by
          have : u - hc ≤ R / (2 * j01) * Real.cos θc := by simp only [hmax] at hu; linarith [hu.2]
          have hm := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * j01 / R)
          have hcancel : 2 * j01 / R * (R / (2 * j01) * Real.cos θc) = Real.cos θc := by
            field_simp [hj01.ne', hR.ne']
          linarith
        by_cases huc : u = hc
        · subst huc
          simp only [pbar, if_pos le_rfl, sub_self, mul_zero, sub_zero]
          have hkm : (kmax * hc) ^ 2 = (Real.sin θc) ^ 2 := by simp only [hc]; field_simp [hkmax.ne']
          rw [hkm, show 1 - (Real.sin θc) ^ 2 = (Real.cos θc) ^ 2 by linarith [Real.sin_sq_add_cos_sq θc],
              Real.sqrt_sq hcos_θc.le]
        · have hgt : hc < u := lt_of_le_of_ne hu.1 (Ne.symm huc)
          simp only [pbar, if_neg (not_le.mpr hgt), max_eq_right hnn]
      rw [intervalIntegral.integral_congr heq]
      have hF : ∀ u ∈ Set.uIcc hc hmax,
          HasDerivAt (fun t => Real.cos θc * (t - hc) - (j01 / R) * (t - hc) ^ 2)
            (Real.cos θc - (2 * j01 / R) * (u - hc)) u := by
        intro u _
        have hlin : HasDerivAt (fun t : ℝ => t - hc) 1 u := by
          simpa using (hasDerivAt_id' u).sub_const hc
        have h1 := (hlin.const_mul (Real.cos θc)).sub ((hlin.pow 2).const_mul (j01 / R))
        have hval : Real.cos θc * 1 - j01 / R * ((2 : ℕ) * (u - hc) ^ (2 - 1) * 1) =
            Real.cos θc - 2 * j01 / R * (u - hc) := by push_cast; ring
        rwa [hval] at h1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((by fun_prop : Continuous fun u : ℝ => Real.cos θc - (2 * j01 / R) * (u - hc)).intervalIntegrable hc hmax)]
      have hsub : hmax - hc = R / (2 * j01) * Real.cos θc := by simp only [hmax]; ring
      rw [hsub, sub_self]
      field_simp [hj01.ne', hR.ne']
      ring
    rw [hleft, hright]
    unfold phiImm
    have htan_eq : Real.sin θc / Real.cos θc = 2 * j01 / Λ := by
      rw [← Real.tan_eq_sin_div_cos]; exact htan_θc
    have hsin_eq : Real.sin θc = (2 * j01 / Λ) * Real.cos θc :=
      (div_eq_iff hcos_θc.ne').mp htan_eq
    have hsc := Real.sin_sq_add_cos_sq θc
    have hΛ_eq : Λ = kmax * R := rfl
    change 1 / kmax * (θc / 2 + Real.sin θc * Real.cos θc / 2) + R / (4 * j01) * Real.cos θc ^ 2 =
      ((1 / 2 : ℝ) * θc + Λ / (4 * j01)) / kmax
    have htr : 1 / kmax * (Real.sin θc * Real.cos θc / 2) + R / (4 * j01) * Real.cos θc ^ 2 =
        Λ / (4 * j01) / kmax := by
      have hcos2 : Real.sin θc * Real.cos θc / 2 + Λ / (4 * j01) * Real.cos θc ^ 2 = Λ / (4 * j01) := by
        have h1 : Real.sin θc * Real.cos θc / 2 = (Λ / (4 * j01)) * (Real.sin θc) ^ 2 := by
          rw [hsin_eq]; field_simp [hj01.ne', hΛ.ne']; ring
        rw [h1, ← mul_add, hsc, mul_one]
      rw [hΛ_eq] at hcos2 ⊢
      have hcomb : 1 / kmax * (Real.sin θc * Real.cos θc / 2) + R / (4 * j01) * Real.cos θc ^ 2 =
          (Real.sin θc * Real.cos θc / 2 + kmax * R / (4 * j01) * Real.cos θc ^ 2) / kmax := by
        field_simp [hkmax.ne', hj01.ne']
      rw [hcomb, hcos2]
    have h1 : 1 / kmax * (θc / 2 + Real.sin θc * Real.cos θc / 2) + R / (4 * j01) * Real.cos θc ^ 2 =
        1 / kmax * (θc / 2) + (1 / kmax * (Real.sin θc * Real.cos θc / 2) + R / (4 * j01) * Real.cos θc ^ 2) := by
      ring
    rw [h1, htr]
    ring
  have hpbar3_eval : (5 / 24 : ℝ) * ∫ u in (0 : ℝ)..hmax, (pbar u) ^ 3 = phiCsImm Λ j01 / kmax := by
    have i1 : IntervalIntegrable (fun u => (pbar u) ^ 3) volume 0 hc :=
      ((hpbar_cont.mono (Icc_subset_Icc_right hhmax_gt.le)).pow 3).intervalIntegrable_of_Icc hhc_pos.le
    have i2 : IntervalIntegrable (fun u => (pbar u) ^ 3) volume hc hmax :=
      ((hpbar_cont.mono (Icc_subset_Icc_left hhc_pos.le)).pow 3).intervalIntegrable_of_Icc hhmax_gt.le
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    have hleft : ∫ u in (0 : ℝ)..hc, (pbar u) ^ 3 =
        (1 / kmax) * ∫ θ in (0 : ℝ)..θc, (Real.cos θ) ^ 4 := by
      have heq : EqOn (fun u => (pbar u) ^ 3) (fun u => (Real.sqrt (1 - (kmax * u) ^ 2)) ^ 3) (Set.uIcc 0 hc) := by
        intro u hu; rw [Set.uIcc_of_le hhc_pos.le] at hu; simp [pbar, hu.2]
      rw [intervalIntegral.integral_congr heq]
      have hsub : ∫ θ in (0 : ℝ)..θc,
          (Real.sqrt (1 - (kmax * (Real.sin θ / kmax)) ^ 2)) ^ 3 * (Real.cos θ / kmax) =
          ∫ u in (0 : ℝ)..hc, (Real.sqrt (1 - (kmax * u) ^ 2)) ^ 3 := by
        have := intervalIntegral.integral_comp_mul_deriv'
          (f := fun θ => Real.sin θ / kmax) (f' := fun θ => Real.cos θ / kmax)
          (g := fun u => (Real.sqrt (1 - (kmax * u) ^ 2)) ^ 3) (a := (0 : ℝ)) (b := θc)
          (fun θ _ => (Real.hasDerivAt_sin θ).div_const kmax)
          ((by fun_prop : Continuous fun θ : ℝ => Real.cos θ / kmax).continuousOn)
          ((by fun_prop : Continuous fun u : ℝ => (Real.sqrt (1 - (kmax * u) ^ 2)) ^ 3).continuousOn)
        simpa [Real.sin_zero, zero_div, hc] using this
      rw [← hsub]
      have hcongr2 : EqOn
          (fun θ => (Real.sqrt (1 - (kmax * (Real.sin θ / kmax)) ^ 2)) ^ 3 * (Real.cos θ / kmax))
          (fun θ => (1 / kmax) * (Real.cos θ) ^ 4) (Set.uIcc 0 θc) := by
        intro θ hθ
        rw [Set.uIcc_of_le hθc_pos.le] at hθ
        have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [hθ.1, Real.pi_pos], le_trans hθ.2 hθc_lt.le⟩
        have hkm : kmax * (Real.sin θ / kmax) = Real.sin θ := mul_div_cancel₀ _ hkmax.ne'
        dsimp only
        rw [hkm, show 1 - (Real.sin θ) ^ 2 = (Real.cos θ) ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
            Real.sqrt_sq hcos_nn]
        ring
      rw [intervalIntegral.integral_congr hcongr2, intervalIntegral.integral_const_mul]
    have hright : ∫ u in hc..hmax, (pbar u) ^ 3 = (R / (8 * j01)) * (Real.cos θc) ^ 4 := by
      have heq : EqOn (fun u => (pbar u) ^ 3)
          (fun u => (Real.cos θc - (2 * j01 / R) * (u - hc)) ^ 3) (Set.uIcc hc hmax) := by
        intro u hu
        rw [Set.uIcc_of_le hhmax_gt.le] at hu
        have hnn : 0 ≤ Real.cos θc - (2 * j01 / R) * (u - hc) := by
          have : u - hc ≤ R / (2 * j01) * Real.cos θc := by simp only [hmax] at hu; linarith [hu.2]
          have hm := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * j01 / R)
          have hcancel : 2 * j01 / R * (R / (2 * j01) * Real.cos θc) = Real.cos θc := by
            field_simp [hj01.ne', hR.ne']
          linarith
        dsimp only
        congr 1
        by_cases huc : u = hc
        · subst huc
          simp only [pbar, if_pos le_rfl, sub_self, mul_zero, sub_zero]
          have hkm : (kmax * hc) ^ 2 = (Real.sin θc) ^ 2 := by simp only [hc]; field_simp [hkmax.ne']
          rw [hkm, show 1 - (Real.sin θc) ^ 2 = (Real.cos θc) ^ 2 by linarith [Real.sin_sq_add_cos_sq θc],
              Real.sqrt_sq hcos_θc.le]
        · have hgt : hc < u := lt_of_le_of_ne hu.1 (Ne.symm huc)
          simp only [pbar, if_neg (not_le.mpr hgt), max_eq_right hnn]
      rw [intervalIntegral.integral_congr heq]
      have hF : ∀ u ∈ Set.uIcc hc hmax,
          HasDerivAt (fun t => -(R / (8 * j01)) * (Real.cos θc - (2 * j01 / R) * (t - hc)) ^ 4)
            ((Real.cos θc - (2 * j01 / R) * (u - hc)) ^ 3) u := by
        intro u _
        have hlin : HasDerivAt (fun t => Real.cos θc - (2 * j01 / R) * (t - hc)) (-(2 * j01 / R)) u := by
          have hs : HasDerivAt (fun t : ℝ => t - hc) 1 u := by
            simpa using (hasDerivAt_id' u).sub_const hc
          have h1 := (hasDerivAt_const u (Real.cos θc)).sub (hs.const_mul (2 * j01 / R))
          have hval : 0 - 2 * j01 / R * 1 = -(2 * j01 / R) := by ring
          rwa [hval] at h1
        have h1 := (hlin.pow 4).const_mul (-(R / (8 * j01)))
        have hval : -(R / (8 * j01)) * ((4 : ℕ) * (Real.cos θc - 2 * j01 / R * (u - hc)) ^ (4 - 1) *
            -(2 * j01 / R)) = (Real.cos θc - 2 * j01 / R * (u - hc)) ^ 3 := by
          push_cast; field_simp [hj01.ne', hR.ne']; ring
        rwa [hval] at h1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((by fun_prop : Continuous fun u : ℝ => (Real.cos θc - (2 * j01 / R) * (u - hc)) ^ 3).intervalIntegrable hc hmax)]
      have hsub : hmax - hc = R / (2 * j01) * Real.cos θc := by simp only [hmax]; ring
      rw [hsub, sub_self]
      have hzero : Real.cos θc - 2 * j01 / R * (R / (2 * j01) * Real.cos θc) = 0 := by
        field_simp [hj01.ne', hR.ne']; ring
      rw [hzero]; simp
    rw [hleft, hright]
    unfold phiCsImm
    have hΛ_eq : Λ = kmax * R := rfl
    change (5 / 24 : ℝ) * (1 / kmax * (∫ θ in (0 : ℝ)..θc, Real.cos θ ^ 4) +
        R / (8 * j01) * Real.cos θc ^ 4) =
      (5 / 24 : ℝ) * ((∫ θ in (0 : ℝ)..θc, Real.cos θ ^ 4) + Λ / (8 * j01) * Real.cos θc ^ 4) / kmax
    rw [hΛ_eq]
    field_simp [hkmax.ne', hj01.ne']
  rw [hpbar_eval] at hCc_pbar
  rw [hpbar3_eval] at hCs_pbar
  exact ⟨hphi_gt, hCc_pbar, hCs_pbar⟩

end ChargedParticleOptics
