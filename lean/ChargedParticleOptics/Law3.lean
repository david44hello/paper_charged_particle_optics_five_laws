-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ChargedParticleOptics.Defs

/-!
# Law 3: Relativistic Crossed-Field (E × B) Achromat Breakdown and Energy Law

Formalizes all five parts of Theorem 5.1 (`thm:law3`):
- Direct proof of the sharp 1D Dirichlet Poincaré inequality on `[z_o, z_i]`
- Part (i): Exact relativistic crossed-field chromatic matrix identity (Eq. `eq:Cc_ExB`)
- Part (ii): Round-beam chromatic-trace no-go (`tr(Xᵀ (q D_E) X) ≥ -|q| g_E (λ₁ - λ₂)`,
  Eq. `eq:round_nogo`), and single-mode 3D harmonic Kel'man–Yavor column (`C_c = 0`,
  stigmatic `X(0) = X(L) = 0`, strictly line-image-free `det X > 0` on `(0, L)`)
- Part (iii): Parameter-free relativistic breakdown-length floor
  `E_br L² / R_c ≥ π² (m c² / e) γ₀ (γ₀² - 1)` (Eq. `eq:Ebr_ceiling`)
- Part (iv): Stored electrostatic bore-energy floor via sharp 1D `H₀¹ ↪ L⁴` Sobolev
  constant `C_{Sob,4} = 3 / (64 𝒦₀⁴)` (Eq. `eq:UE_floor`)
- Part (v): Varying-potential deceleration extension (Eq. `eq:Ebr_decel`)
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Matrix

namespace ChargedParticleOptics

/-- Sharp 1D Dirichlet Poincaré inequality on `[a, b]` (`a < b`, `L = b - a`):
for `C¹` `u` on `[a, b]` with `u(a) = u(b) = 0`,
`∫_a^b u(z)² dz ≤ (L / π)² ∫_a^b (u'(z))² dz`. -/
theorem law3_poincare_1d_dirichlet
    {a b : ℝ} (hab : a < b) {u u' : ℝ → ℝ}
    (hu : ∀ z ∈ Icc a b, HasDerivAt u (u' z) z)
    (hu'_cont : ContinuousOn u' (Icc a b))
    (hua : u a = 0) (hub : u b = 0) :
    ∫ z in a..b, (u z) ^ 2 ≤ ((b - a) / Real.pi) ^ 2 * ∫ z in a..b, (u' z) ^ 2 := by
  set L := b - a
  have hL : 0 < L := sub_pos.mpr hab
  have hpi : 0 < Real.pi := Real.pi_pos
  set ω := Real.pi / L
  have hω : 0 < ω := div_pos hpi hL
  have hu_cont : ContinuousOn u (Icc a b) := fun z hz => (hu z hz).continuousAt.continuousWithinAt
  have hint_diff : IntervalIntegrable (fun z => (u' z) ^ 2 - ω ^ 2 * (u z) ^ 2) volume a b :=
    ((hu'_cont.pow 2).sub ((hu_cont.pow 2).const_mul (ω ^ 2))).intervalIntegrable_of_Icc hab.le
  -- Define g(z) = ω * (cos (ω (z - a)) / sin (ω (z - a))) * (u z)^2
  set g : ℝ → ℝ := fun z => ω * (Real.cos (ω * (z - a)) / Real.sin (ω * (z - a))) * (u z) ^ 2
  -- For every ε ∈ (0, L/2), g(b - ε) - g(a + ε) ≤ ∫_{a+ε}^{b-ε} ((u')^2 - ω^2 u^2)
  have hsub_ineq : ∀ ε : ℝ, 0 < ε → ε < L / 2 →
      g (b - ε) - g (a + ε) ≤ ∫ z in (a + ε)..(b - ε), ((u' z) ^ 2 - ω ^ 2 * (u z) ^ 2) := by
    intro ε hε0 hεL
    have hab_eps : a + ε ≤ b - ε := by linarith
    have hsin_pos : ∀ z ∈ Icc (a + ε) (b - ε), 0 < Real.sin (ω * (z - a)) := by
      intro z hz
      refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
      · exact mul_pos hω (by linarith [hz.1])
      · have : z - a < L := by linarith [hz.2]
        have hmul := mul_lt_mul_of_pos_left this hω
        simpa [ω, div_mul_cancel₀ _ hL.ne'] using hmul
    have hg_deriv : ∀ z ∈ Set.uIcc (a + ε) (b - ε),
        HasDerivAt g
          ((u' z) ^ 2 - ω ^ 2 * (u z) ^ 2 -
            (u' z - ω * (Real.cos (ω * (z - a)) / Real.sin (ω * (z - a))) * u z) ^ 2) z := by
      intro z hz
      rw [Set.uIcc_of_le hab_eps] at hz
      have hz_ab : z ∈ Icc a b := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hsp : Real.sin (ω * (z - a)) ≠ 0 := (hsin_pos z hz).ne'
      have hlin : HasDerivAt (fun t => ω * (t - a)) ω z := by
        simpa using ((hasDerivAt_id z).sub_const a).const_mul ω
      have hcos : HasDerivAt (fun t => Real.cos (ω * (t - a)))
          (-Real.sin (ω * (z - a)) * ω) z := (Real.hasDerivAt_cos _).comp z hlin
      have hsin : HasDerivAt (fun t => Real.sin (ω * (t - a)))
          (Real.cos (ω * (z - a)) * ω) z := (Real.hasDerivAt_sin _).comp z hlin
      have hcot : HasDerivAt (fun t => Real.cos (ω * (t - a)) / Real.sin (ω * (t - a)))
          (-ω / Real.sin (ω * (z - a)) ^ 2) z := by
        have hq := hcos.div hsin hsp
        have hval : ((-Real.sin (ω * (z - a)) * ω) * Real.sin (ω * (z - a)) -
            Real.cos (ω * (z - a)) * (Real.cos (ω * (z - a)) * ω)) /
            Real.sin (ω * (z - a)) ^ 2 = -ω / Real.sin (ω * (z - a)) ^ 2 := by
          have hsc := Real.sin_sq_add_cos_sq (ω * (z - a))
          have hnum : (-Real.sin (ω * (z - a)) * ω) * Real.sin (ω * (z - a)) -
              Real.cos (ω * (z - a)) * (Real.cos (ω * (z - a)) * ω) = -ω := by nlinarith
          rw [hnum]
        rwa [hval] at hq
      have hu2 : HasDerivAt (fun t => (u t) ^ 2) (2 * u z * u' z) z := by
        have h := (hu z hz_ab).pow 2
        have hval : (2 : ℕ) * (u z) ^ (2 - 1) * u' z = 2 * u z * u' z := by push_cast; ring
        rwa [hval] at h
      have hmul := (hcot.const_mul ω).mul hu2
      have hval : ω * (-ω / Real.sin (ω * (z - a)) ^ 2) * (u z) ^ 2 +
          ω * (Real.cos (ω * (z - a)) / Real.sin (ω * (z - a))) * (2 * u z * u' z) =
          (u' z) ^ 2 - ω ^ 2 * (u z) ^ 2 -
            (u' z - ω * (Real.cos (ω * (z - a)) / Real.sin (ω * (z - a))) * u z) ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq (ω * (z - a))
        field_simp [hsp]
        linear_combination ω ^ 2 * u z ^ 2 * hsc
      rwa [hval] at hmul
    have hcont_g' : ContinuousOn
        (fun z => (u' z) ^ 2 - ω ^ 2 * (u z) ^ 2 -
          (u' z - ω * (Real.cos (ω * (z - a)) / Real.sin (ω * (z - a))) * u z) ^ 2)
        (Icc (a + ε) (b - ε)) := by
      have hsub : Icc (a + ε) (b - ε) ⊆ Icc a b := Icc_subset_Icc (by linarith) (by linarith)
      have hc_sin : ContinuousOn (fun z => Real.sin (ω * (z - a))) (Icc (a + ε) (b - ε)) :=
        (by fun_prop : Continuous fun z : ℝ => Real.sin (ω * (z - a))).continuousOn
      have hc_cos : ContinuousOn (fun z => Real.cos (ω * (z - a))) (Icc (a + ε) (b - ε)) :=
        (by fun_prop : Continuous fun z : ℝ => Real.cos (ω * (z - a))).continuousOn
      have hc_cot : ContinuousOn (fun z => Real.cos (ω * (z - a)) / Real.sin (ω * (z - a)))
          (Icc (a + ε) (b - ε)) :=
        hc_cos.div hc_sin fun z hz => (hsin_pos z hz).ne'
      exact (((hu'_cont.mono hsub).pow 2).sub (((hu_cont.mono hsub).pow 2).const_mul (ω ^ 2))).sub
        (((hu'_cont.mono hsub).sub ((hc_cot.const_mul ω).mul (hu_cont.mono hsub))).pow 2)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv
      (hcont_g'.intervalIntegrable_of_Icc hab_eps)
    rw [← hftc]
    have hsub : Icc (a + ε) (b - ε) ⊆ Icc a b := Icc_subset_Icc (by linarith) (by linarith)
    refine intervalIntegral.integral_mono_on hab_eps (hcont_g'.intervalIntegrable_of_Icc hab_eps)
      ((((hu'_cont.mono hsub).pow 2).sub
        (((hu_cont.mono hsub).pow 2).const_mul (ω ^ 2))).intervalIntegrable_of_Icc hab_eps)
      fun z _ => ?_
    nlinarith [sq_nonneg (u' z - ω * (Real.cos (ω * (z - a)) / Real.sin (ω * (z - a))) * u z)]
  -- Pass ε → 0+
  have hga_tendsto : Tendsto (fun ε => g (a + ε)) (𝓝[>] 0) (𝓝 0) := by
    have hsin_slope : Tendsto (fun ε => Real.sin (ω * ε) / ε) (𝓝[>] 0) (𝓝 ω) := by
      have hd : HasDerivAt (fun ε : ℝ => Real.sin (ω * ε)) ω 0 := by
        have hlin : HasDerivAt (fun ε : ℝ => ω * ε) ω 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul ω
        have h1 : HasDerivAt (fun ε : ℝ => Real.sin (ω * ε)) (Real.cos (ω * 0) * ω) 0 :=
          (Real.hasDerivAt_sin (ω * 0)).comp (0 : ℝ) hlin
        simpa using h1
      have hts := hd.tendsto_slope_zero_right
      simpa [slope, Real.sin_zero, div_eq_inv_mul] using hts
    have hu_slope : Tendsto (fun ε => u (a + ε) / ε) (𝓝[>] 0) (𝓝 (u' a)) := by
      have hts := (hu a (left_mem_Icc.mpr hab.le)).tendsto_slope_zero_right
      simpa [slope, hua, div_eq_inv_mul] using hts
    have hu_zero : Tendsto (fun ε => u (a + ε)) (𝓝[>] 0) (𝓝 0) := by
      have hca := (hu a (left_mem_Icc.mpr hab.le)).continuousAt
      have h1 : Tendsto (fun ε : ℝ => a + ε) (𝓝[>] 0) (𝓝 a) := by
        have := (by fun_prop : Continuous fun ε : ℝ => a + ε).continuousAt (x := (0 : ℝ))
        simpa using this.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (u ∘ fun ε : ℝ => a + ε) (𝓝[>] 0) (𝓝 (u a)) := hca.tendsto.comp h1
      simpa only [Function.comp_def, hua] using h2
    have hcos_one : Tendsto (fun ε => Real.cos (ω * ε)) (𝓝[>] 0) (𝓝 1) := by
      have := (by fun_prop : Continuous fun ε : ℝ => Real.cos (ω * ε)).continuousAt (x := (0 : ℝ))
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun ε =>
        ω * Real.cos (ω * ε) * ((u (a + ε) / ε) / (Real.sin (ω * ε) / ε)) * u (a + ε))
        (𝓝[>] 0) (𝓝 (ω * 1 * (u' a / ω) * 0)) :=
      (((tendsto_const_nhds.mul hcos_one).mul (hu_slope.div hsin_slope hω.ne')).mul hu_zero)
    simp only [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [g, add_sub_cancel_left]
    field_simp [hε.ne']
  have hgb_tendsto : Tendsto (fun ε => g (b - ε)) (𝓝[>] 0) (𝓝 0) := by
    have hsin_slope : Tendsto (fun ε => Real.sin (ω * ε) / ε) (𝓝[>] 0) (𝓝 ω) := by
      have hd : HasDerivAt (fun ε : ℝ => Real.sin (ω * ε)) ω 0 := by
        have hlin : HasDerivAt (fun ε : ℝ => ω * ε) ω 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul ω
        have h1 : HasDerivAt (fun ε : ℝ => Real.sin (ω * ε)) (Real.cos (ω * 0) * ω) 0 :=
          (Real.hasDerivAt_sin (ω * 0)).comp (0 : ℝ) hlin
        simpa using h1
      have hts := hd.tendsto_slope_zero_right
      simpa [slope, Real.sin_zero, div_eq_inv_mul] using hts
    have hu_slope : Tendsto (fun ε => u (b - ε) / ε) (𝓝[>] 0) (𝓝 (-u' b)) := by
      have hcomp : HasDerivAt (fun ε : ℝ => u (b - ε)) (-u' b) 0 := by
        have h1 : HasDerivAt (fun ε : ℝ => b - ε) (-1) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_sub b
        have h2 : HasDerivAt (fun ε : ℝ => u (b - ε)) (u' (b - 0) * (-1)) 0 :=
          HasDerivAt.comp (0 : ℝ) (by simpa using hu b (right_mem_Icc.mpr hab.le)) h1
        simpa using h2
      have hts := hcomp.tendsto_slope_zero_right
      simpa [slope, hub, div_eq_inv_mul] using hts
    have hu_zero : Tendsto (fun ε => u (b - ε)) (𝓝[>] 0) (𝓝 0) := by
      have hca := (hu b (right_mem_Icc.mpr hab.le)).continuousAt
      have h1 : Tendsto (fun ε : ℝ => b - ε) (𝓝[>] 0) (𝓝 b) := by
        have := (by fun_prop : Continuous fun ε : ℝ => b - ε).continuousAt (x := (0 : ℝ))
        simpa using this.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (u ∘ fun ε : ℝ => b - ε) (𝓝[>] 0) (𝓝 (u b)) := hca.tendsto.comp h1
      simpa only [Function.comp_def, hub] using h2
    have hcos_neg : Tendsto (fun ε => -Real.cos (ω * ε)) (𝓝[>] 0) (𝓝 (-1)) := by
      have := (by fun_prop : Continuous fun ε : ℝ => -Real.cos (ω * ε)).continuousAt (x := (0 : ℝ))
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun ε =>
        ω * (-Real.cos (ω * ε)) * ((u (b - ε) / ε) / (Real.sin (ω * ε) / ε)) * u (b - ε))
        (𝓝[>] 0) (𝓝 (ω * (-1) * (-u' b / ω) * 0)) :=
      (((tendsto_const_nhds.mul hcos_neg).mul (hu_slope.div hsin_slope hω.ne')).mul hu_zero)
    simp only [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [g]
    have harg : ω * (b - ε - a) = Real.pi - ω * ε := by
      simp only [ω, L]; field_simp [hL.ne']; ring
    rw [harg, Real.cos_pi_sub, Real.sin_pi_sub]
    field_simp [hε.ne']
  have hint_tendsto : Tendsto
      (fun ε => ∫ z in (a + ε)..(b - ε), ((u' z) ^ 2 - ω ^ 2 * (u z) ^ 2))
      (𝓝[>] 0) (𝓝 (∫ z in a..b, ((u' z) ^ 2 - ω ^ 2 * (u z) ^ 2))) := by
    have hcont_diff : ContinuousOn (fun z => (u' z) ^ 2 - ω ^ 2 * (u z) ^ 2) (Icc a b) :=
      (hu'_cont.pow 2).sub ((hu_cont.pow 2).const_mul (ω ^ 2))
    have hion : IntegrableOn (fun z => (u' z) ^ 2 - ω ^ 2 * (u z) ^ 2) (Set.uIcc a b) volume := by
      rw [Set.uIcc_of_le hab.le]
      exact hcont_diff.integrableOn_Icc
    have hcont_F : ContinuousOn (fun x => ∫ z in a..x, ((u' z) ^ 2 - ω ^ 2 * (u z) ^ 2)) (Icc a b) := by
      have h1 := intervalIntegral.continuousOn_primitive_interval hion
      simpa [Set.uIcc_of_le hab.le] using h1
    have h1 : Tendsto (fun ε => ∫ z in a..(b - ε), ((u' z) ^ 2 - ω ^ 2 * (u z) ^ 2))
        (𝓝[>] 0) (𝓝 (∫ z in a..b, ((u' z) ^ 2 - ω ^ 2 * (u z) ^ 2))) := by
      have ht : Tendsto (fun ε : ℝ => b - ε) (𝓝[>] 0) (𝓝[Icc a b] b) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have := (by fun_prop : Continuous fun ε : ℝ => b - ε).continuousAt (x := (0 : ℝ))
          simpa using this.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT hL] with ε hε
          exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
      exact (hcont_F b (right_mem_Icc.mpr hab.le)).tendsto.comp ht
    have h2 : Tendsto (fun ε => ∫ z in a..(a + ε), ((u' z) ^ 2 - ω ^ 2 * (u z) ^ 2))
        (𝓝[>] 0) (𝓝 0) := by
      have ht : Tendsto (fun ε : ℝ => a + ε) (𝓝[>] 0) (𝓝[Icc a b] a) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have := (by fun_prop : Continuous fun ε : ℝ => a + ε).continuousAt (x := (0 : ℝ))
          simpa using this.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT hL] with ε hε
          exact ⟨by linarith [hε.1], by linarith [hε.2]⟩
      have hcomp := (hcont_F a (left_mem_Icc.mpr hab.le)).tendsto.comp ht
      simpa only [Function.comp_def, intervalIntegral.integral_same] using hcomp
    have hsub := h1.sub h2
    simp only [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hL)] with ε hε
    have hint1 : IntervalIntegrable (fun z => (u' z) ^ 2 - ω ^ 2 * (u z) ^ 2) volume a (a + ε) :=
      hint_diff.mono_set (Set.uIcc_subset_uIcc (left_mem_uIcc) (by
        rw [Set.uIcc_of_le hab.le]; exact ⟨by linarith [hε.1], by linarith [hε.2]⟩))
    have hint2 : IntervalIntegrable (fun z => (u' z) ^ 2 - ω ^ 2 * (u z) ^ 2) volume (a + ε) (b - ε) :=
      hint_diff.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le hab.le]; exact ⟨by linarith [hε.1], by linarith [hε.2]⟩)
        (by rw [Set.uIcc_of_le hab.le]; exact ⟨by linarith [hε.2], by linarith [hε.1]⟩))
    linarith [intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hnonneg : 0 ≤ ∫ z in a..b, ((u' z) ^ 2 - ω ^ 2 * (u z) ^ 2) := by
    have hfg : Tendsto (fun ε => g (b - ε) - g (a + ε)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hgb_tendsto.sub hga_tendsto
    refine le_of_tendsto_of_tendsto hfg hint_tendsto ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hL)] with ε hε
    exact hsub_ineq ε hε.1 hε.2
  have hi1 : IntervalIntegrable (fun z => (u' z) ^ 2) volume a b :=
    (hu'_cont.pow 2).intervalIntegrable_of_Icc hab.le
  have hi2 : IntervalIntegrable (fun z => ω ^ 2 * (u z) ^ 2) volume a b :=
    ((hu_cont.pow 2).const_mul (ω ^ 2)).intervalIntegrable_of_Icc hab.le
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul] at hnonneg
  have hω2_pos : 0 < ω ^ 2 := sq_pos_of_pos hω
  have hmul : ω ^ 2 * ∫ z in a..b, (u z) ^ 2 ≤ ∫ z in a..b, (u' z) ^ 2 := by linarith
  have hinv : ((b - a) / Real.pi) ^ 2 = (ω ^ 2)⁻¹ := by
    simp only [ω, L]
    rw [← inv_pow, inv_div]
  rw [hinv]
  exact (le_inv_mul_iff₀ hω2_pos).mpr hmul

/-- Theorem 5.1(i), Eq. `eq:Cc_ExB`: Exact relativistic crossed-field chromatic matrix identity. -/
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
    -((p0 * v0 / 2) • ((X' z_i)ᵀ * Xd z_i)) = CcExBMatrix q γ0 p0 v0 D_E X X' z_o z_i := by
  have hX_cont : ∀ i j, ContinuousOn (fun z => X z i j) (Icc z_o z_i) := fun i j z hz =>
    (hX z hz i j).continuousAt.continuousWithinAt
  -- Define F(z) = (v0 / 2) * (p0 * (Xᵀ Xd' - X'ᵀ Xd) + q B (Xᵀ J Xd)) + (1/2) (Xᵀ X')
  -- Then F'(z) = (1/2) X'ᵀ X' + (q / (2 γ0^2 p0 v0)) Xᵀ D_E X!
  set F : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun z =>
    (p0 * v0 / 2) • ((X z)ᵀ * Xd' z - (X' z)ᵀ * Xd z) +
    (v0 * q * B z / 2) • ((X z)ᵀ * JMat * Xd z) +
    (1 / 2 : ℝ) • ((X z)ᵀ * X' z)
  have hF_deriv : ∀ z ∈ Set.uIcc z_o z_i, ∀ i j : Fin 2,
      HasDerivAt (fun t => F t i j)
        (((1 / 2 : ℝ) • ((X' z)ᵀ * X' z) +
          (1 / (2 * γ0 ^ 2 * p0 * v0)) • ((X z)ᵀ * (q • D_E z) * X z)) i j) z := by
    intro z hz i j
    rw [Set.uIcc_of_le hzi.le] at hz
    have hmul_deriv : ∀ (A A' C C' : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (r s : Fin 2),
        (∀ a b, HasDerivAt (fun t => A t a b) (A' z a b) z) →
        (∀ a b, HasDerivAt (fun t => C t a b) (C' z a b) z) →
        HasDerivAt (fun t => (A t * C t) r s) ((A' z * C z + A z * C' z) r s) z := by
      intro A A' C C' r s hA hC
      have heq : (fun t => (A t * C t) r s) =
          fun t => A t r 0 * C t 0 s + A t r 1 * C t 1 s := by
        funext t; simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [heq]
      have hd := ((hA r 0).mul (hC 0 s)).add ((hA r 1).mul (hC 1 s))
      have hval : (A' z r 0 * C z 0 s + A z r 0 * C' z 0 s) +
          (A' z r 1 * C z 1 s + A z r 1 * C' z 1 s) =
          (A' z * C z + A z * C' z) r s := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
      rwa [hval] at hd
    have hXt : ∀ r s, HasDerivAt (fun t => (X t)ᵀ r s) ((X' z)ᵀ r s) z :=
      fun r s => hX z hz s r
    have hX't : ∀ r s, HasDerivAt (fun t => (X' t)ᵀ r s) ((X'' z)ᵀ r s) z :=
      fun r s => hX' z hz s r
    have hd1 := hmul_deriv (fun t => (X t)ᵀ) (fun t => (X' t)ᵀ) Xd' Xd'' i j hXt (hXd' z hz)
    have hd2 := hmul_deriv (fun t => (X' t)ᵀ) (fun t => (X'' t)ᵀ) Xd Xd' i j hX't (hXd z hz)
    have hJX : ∀ r s, HasDerivAt (fun t => (JMat * Xd t) r s) ((JMat * Xd' z) r s) z :=
      fun r s => by
        have h := hmul_deriv (fun _ => JMat) (fun _ => 0) Xd Xd' r s
          (fun a b => hasDerivAt_const z _) (hXd z hz)
        simpa using h
    have hd3 := hmul_deriv (fun t => (X t)ᵀ) (fun t => (X' t)ᵀ)
      (fun t => JMat * Xd t) (fun t => JMat * Xd' t) i j hXt hJX
    have hd3_sc := ((hB z hz).const_mul (v0 * q / 2)).mul hd3
    have hd4 := hmul_deriv (fun t => (X t)ᵀ) (fun t => (X' t)ᵀ) X' X'' i j hXt (hX' z hz)
    have hF_raw : HasDerivAt (fun t => F t i j)
        ((p0 * v0 / 2) * (((X' z)ᵀ * Xd' z + (X z)ᵀ * Xd'' z) i j -
            ((X'' z)ᵀ * Xd z + (X' z)ᵀ * Xd' z) i j) +
          (v0 * q / 2 * B' z * ((X z)ᵀ * (JMat * Xd z)) i j +
            v0 * q / 2 * B z * ((X' z)ᵀ * (JMat * Xd z) + (X z)ᵀ * (JMat * Xd' z)) i j) +
          (1 / 2 : ℝ) * (((X' z)ᵀ * X' z + (X z)ᵀ * X'' z) i j)) z := by
      have hsub := ((hd1.sub hd2).const_mul (p0 * v0 / 2)).add hd3_sc |>.add (hd4.const_mul (1 / 2))
      refine hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      simp only [F, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]
      ring
    -- Use hodeX and hodeXd algebraically!
    have hJT : JMatᵀ = -JMat := by ext r s; fin_cases r <;> fin_cases s <;> simp [JMat]
    have hX_T : p0 • (X'' z)ᵀ - (q * B z) • ((X' z)ᵀ * JMat) -
        ((1 / 2 : ℝ) * q * B' z) • ((X z)ᵀ * JMat) +
        (q / v0) • ((X z)ᵀ * D_E z) + q • ((X z)ᵀ * G_B z) = 0 := by
      have h := congr_arg Matrix.transpose (hodeX z hz)
      simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
        Matrix.transpose_zero, hJT, hDE_symm z hz, hGB_symm z hz, Matrix.mul_neg,
        smul_neg] at h
      ext r s
      have hrs := congr_fun (congr_fun h r) s
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
        Matrix.zero_apply, smul_eq_mul] at hrs ⊢
      linarith
    have h1 : (X z)ᵀ * (p0 • Xd'' z + (q * B z) • (JMat * Xd' z) +
        ((1 / 2 : ℝ) * q * B' z) • (JMat * Xd z) + (q / v0) • (D_E z * Xd z) +
        q • (G_B z * Xd z)) =
        (X z)ᵀ * (-((1 / v0) • X'' z - (q / (γ0 ^ 2 * p0 * v0 ^ 2)) • (D_E z * X z))) := by
      have hneg := neg_eq_iff_eq_neg.mp (hodeXd z hz)
      rw [hneg]
    have h2 : (p0 • (X'' z)ᵀ - (q * B z) • ((X' z)ᵀ * JMat) -
        ((1 / 2 : ℝ) * q * B' z) • ((X z)ᵀ * JMat) +
        (q / v0) • ((X z)ᵀ * D_E z) + q • ((X z)ᵀ * G_B z)) * Xd z = 0 := by
      rw [hX_T, Matrix.zero_mul]
    have h1ij := congr_fun (congr_fun h1 i) j
    have h2ij := congr_fun (congr_fun h2 i) j
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      Matrix.zero_apply, smul_eq_mul] at h1ij h2ij
    have hcomb : p0 * ((X z)ᵀ * Xd'' z) i j - p0 * ((X'' z)ᵀ * Xd z) i j +
        q * B z * ((X z)ᵀ * (JMat * Xd' z)) i j +
        q * B z * ((X' z)ᵀ * (JMat * Xd z)) i j +
        q * B' z * ((X z)ᵀ * (JMat * Xd z)) i j =
        -(1 / v0) * ((X z)ᵀ * X'' z) i j +
        q / (γ0 ^ 2 * p0 * v0 ^ 2) * ((X z)ᵀ * (D_E z * X z)) i j := by
      linarith
    have hrew :
        (p0 * v0 / 2) * (((X' z)ᵀ * Xd' z + (X z)ᵀ * Xd'' z) i j -
            ((X'' z)ᵀ * Xd z + (X' z)ᵀ * Xd' z) i j) +
          (v0 * q / 2 * B' z * ((X z)ᵀ * (JMat * Xd z)) i j +
            v0 * q / 2 * B z * ((X' z)ᵀ * (JMat * Xd z) + (X z)ᵀ * (JMat * Xd' z)) i j) +
          (1 / 2 : ℝ) * (((X' z)ᵀ * X' z + (X z)ᵀ * X'' z) i j) =
        ((1 / 2 : ℝ) • ((X' z)ᵀ * X' z) +
          (1 / (2 * γ0 ^ 2 * p0 * v0)) • ((X z)ᵀ * (q • D_E z) * X z)) i j := by
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc, smul_eq_mul]
      have hdiv := congr_arg (fun t => (v0 / 2) * t) hcomb
      have hlhs : p0 * v0 / 2 * (((X' z)ᵀ * Xd' z) i j + ((X z)ᵀ * Xd'' z) i j -
          (((X'' z)ᵀ * Xd z) i j + ((X' z)ᵀ * Xd' z) i j)) +
          (v0 * q / 2 * B' z * ((X z)ᵀ * (JMat * Xd z)) i j +
            v0 * q / 2 * B z * (((X' z)ᵀ * (JMat * Xd z)) i j + ((X z)ᵀ * (JMat * Xd' z)) i j)) =
          (v0 / 2) * (p0 * ((X z)ᵀ * Xd'' z) i j - p0 * ((X'' z)ᵀ * Xd z) i j +
            q * B z * ((X z)ᵀ * (JMat * Xd' z)) i j +
            q * B z * ((X' z)ᵀ * (JMat * Xd z)) i j +
            q * B' z * ((X z)ᵀ * (JMat * Xd z)) i j) := by ring
      rw [hlhs, hdiv]
      field_simp [hp0.ne', hv0.ne', hγ0.ne']
      ring
    rwa [hrew] at hF_raw
  ext i j
  have hc1 : ContinuousOn (fun z => ((X' z)ᵀ * X' z) i j) (Icc z_o z_i) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    exact ((hX'_cont 0 i).mul (hX'_cont 0 j)).add ((hX'_cont 1 i).mul (hX'_cont 1 j))
  have hc2 : ContinuousOn (fun z => ((X z)ᵀ * (q • D_E z) * X z) i j) (Icc z_o z_i) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two]
    exact (((((hX_cont 0 i).mul ((hDE_cont 0 0).const_mul q)).add
        ((hX_cont 1 i).mul ((hDE_cont 1 0).const_mul q))).mul (hX_cont 0 j)).add
      ((((hX_cont 0 i).mul ((hDE_cont 0 1).const_mul q)).add
        ((hX_cont 1 i).mul ((hDE_cont 1 1).const_mul q))).mul (hX_cont 1 j)))
  have hint : IntervalIntegrable
      (fun z => (1 / 2 : ℝ) * ((X' z)ᵀ * X' z) i j +
        (1 / (2 * γ0 ^ 2 * p0 * v0)) * ((X z)ᵀ * (q • D_E z) * X z) i j) volume z_o z_i :=
    ((hc1.const_mul (1 / 2)).add
      (hc2.const_mul (1 / (2 * γ0 ^ 2 * p0 * v0)))).intervalIntegrable_of_Icc hzi.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz => hF_deriv z hz i j)
    (by simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using hint)
  have hFzo : F z_o = 0 := by simp [F, hXzo, hXdzo]
  have hFzi : F z_i = -((p0 * v0 / 2) • ((X' z_i)ᵀ * Xd z_i)) := by
    simp [F, hXzi]
  unfold CcExBMatrix matIntegral
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  have hi1 : IntervalIntegrable (fun z => (1 / 2 : ℝ) * ((X' z)ᵀ * X' z) i j) volume z_o z_i :=
    (hc1.const_mul (1 / 2)).intervalIntegrable_of_Icc hzi.le
  have hi2 : IntervalIntegrable
      (fun z => (1 / (2 * γ0 ^ 2 * p0 * v0)) * ((X z)ᵀ * (q • D_E z) * X z) i j) volume z_o z_i :=
    (hc2.const_mul (1 / (2 * γ0 ^ 2 * p0 * v0))).intervalIntegrable_of_Icc hzi.le
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hi1 hi2]
  have hftc' : ∫ z in z_o..z_i,
      ((1 / 2 : ℝ) * ((X' z)ᵀ * X' z) i j +
        (1 / (2 * γ0 ^ 2 * p0 * v0)) * ((X z)ᵀ * (q • D_E z) * X z) i j) =
      F z_i i j - F z_o i j := by
    simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using hftc
  rw [hftc', hFzo, hFzi]
  simp

/-- Theorem 5.1(ii), Eq. `eq:round_nogo`: Round-beam chromatic-trace no-go inequality. -/
theorem law3_round_beam_nogo
    (q d1 d2 lam1 lam2 : ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ)
    (hlam_ge : lam2 ≤ lam1)
    (hsum : lam1 + lam2 = Matrix.trace (X * Xᵀ))
    (hprod : lam1 * lam2 = (X * Xᵀ).det) :
    -|q| * quadrupoleStrength d1 d2 * (lam1 - lam2) ≤
      Matrix.trace (Xᵀ * (q • quadMat d1 d2) * X) := by
  set a := X 0 0 ^ 2 + X 0 1 ^ 2
  set b := X 0 0 * X 1 0 + X 0 1 * X 1 1
  set c := X 1 0 ^ 2 + X 1 1 ^ 2
  have htr : Matrix.trace (Xᵀ * (q • quadMat d1 d2) * X) = q * (d1 * (a - c) - 2 * d2 * b) := by
    simp only [a, b, c, quadMat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  have hsum_eq : a + c = lam1 + lam2 := by
    rw [hsum]
    simp only [a, c, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two]
    ring
  have hdet_eq : a * c - b ^ 2 = lam1 * lam2 := by
    rw [hprod, Matrix.det_fin_two]
    simp only [a, b, c, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    ring
  have hdisc : (a - c) ^ 2 + (2 * b) ^ 2 = (lam1 - lam2) ^ 2 := by
    linear_combination (a + c + lam1 + lam2) * hsum_eq - 4 * hdet_eq
  have hcs : (d1 * (a - c) - 2 * d2 * b) ^ 2 ≤ (d1 ^ 2 + d2 ^ 2) * (lam1 - lam2) ^ 2 := by
    have hid : (d1 ^ 2 + d2 ^ 2) * ((a - c) ^ 2 + (2 * b) ^ 2) -
        (d1 * (a - c) - 2 * d2 * b) ^ 2 = (d1 * (2 * b) + d2 * (a - c)) ^ 2 := by ring
    rw [hdisc] at hid
    nlinarith [sq_nonneg (d1 * (2 * b) + d2 * (a - c))]
  have habs : |d1 * (a - c) - 2 * d2 * b| ≤ quadrupoleStrength d1 d2 * (lam1 - lam2) := by
    unfold quadrupoleStrength
    have hnn : 0 ≤ Real.sqrt (d1 ^ 2 + d2 ^ 2) * (lam1 - lam2) :=
      mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hlam_ge)
    have hsq : (Real.sqrt (d1 ^ 2 + d2 ^ 2) * (lam1 - lam2)) ^ 2 =
        (d1 ^ 2 + d2 ^ 2) * (lam1 - lam2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hsq2 : |d1 * (a - c) - 2 * d2 * b| ^ 2 ≤
        (Real.sqrt (d1 ^ 2 + d2 ^ 2) * (lam1 - lam2)) ^ 2 := by
      rw [sq_abs, hsq]; exact hcs
    nlinarith [abs_nonneg (d1 * (a - c) - 2 * d2 * b)]
  rw [htr]
  have hq_abs : |q * (d1 * (a - c) - 2 * d2 * b)| ≤ |q| * quadrupoleStrength d1 d2 * (lam1 - lam2) := by
    rw [abs_mul, mul_assoc |q|]
    exact mul_le_mul_of_nonneg_left habs (abs_nonneg q)
  linarith [neg_abs_le (q * (d1 * (a - c) - 2 * d2 * b))]

/-- Theorem 5.1(ii), single-mode 3D harmonic Kel'man–Yavor achromat construction. -/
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
    CcExBMatrix q γ0 p0 v0 D_E X X' 0 L = 0 := by
  dsimp only
  have hγ0_pos : 0 < γ0 := by linarith
  have hu'L_pos : 0 < -u' L := neg_pos.mpr hu'L
  have hu_cont : ContinuousOn u (Icc 0 L) := fun z hz => (hu z hz).continuousAt.continuousWithinAt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [hu0, huL]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [hu0, huL]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [div_self hu'0.ne', div_self hu'L_pos.ne']
  · intro z hz
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      mul_zero, sub_zero]
    exact mul_pos (div_pos (hu_pos z hz) hu'0)
      (div_pos (hu_pos (L - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩) hu'L_pos)
  · -- Compute CcExBMatrix entrywise
    have hibp_x : ∫ z in (0 : ℝ)..L, (u' z) ^ 2 =
        lam1 * ∫ z in (0 : ℝ)..L, Real.sin (2 * Real.pi / L * z) * (u z) ^ 2 := by
      have hF : ∀ z ∈ Set.uIcc (0 : ℝ) L,
          HasDerivAt (fun t => u t * u' t)
            ((u' z) ^ 2 - lam1 * Real.sin (2 * Real.pi / L * z) * (u z) ^ 2) z := by
        intro z hz
        rw [Set.uIcc_of_le hL.le] at hz
        have h1 := (hu z hz).mul (hu' z hz)
        have h2 : u'' z = -(lam1 * Real.sin (2 * Real.pi / L * z) * u z) := by linarith [hode z hz]
        rw [h2] at h1
        have hval : u' z * u' z + u z * -(lam1 * Real.sin (2 * Real.pi / L * z) * u z) =
            (u' z) ^ 2 - lam1 * Real.sin (2 * Real.pi / L * z) * (u z) ^ 2 := by ring
        rwa [hval] at h1
      have hc1 : IntervalIntegrable (fun z => (u' z) ^ 2) volume 0 L :=
        (hu'_cont.pow 2).intervalIntegrable_of_Icc hL.le
      have hc2 : IntervalIntegrable
          (fun z => lam1 * Real.sin (2 * Real.pi / L * z) * (u z) ^ 2) volume 0 L :=
        (((by fun_prop : Continuous fun z : ℝ => lam1 * Real.sin (2 * Real.pi / L * z)).continuousOn).mul
          (hu_cont.pow 2)).intervalIntegrable_of_Icc hL.le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc1.sub hc2)
      rw [hu0, huL, zero_mul, zero_mul, sub_self, intervalIntegral.integral_sub hc1 hc2] at hftc
      have hpull : ∫ z in (0 : ℝ)..L, lam1 * Real.sin (2 * Real.pi / L * z) * (u z) ^ 2 =
          lam1 * ∫ z in (0 : ℝ)..L, Real.sin (2 * Real.pi / L * z) * (u z) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; funext z; ring
      linarith
    have hsin_refl : ∀ z : ℝ, Real.sin (2 * Real.pi / L * (L - z)) = -Real.sin (2 * Real.pi / L * z) := by
      intro z
      have harg : 2 * Real.pi / L * (L - z) = 2 * Real.pi - 2 * Real.pi / L * z := by
        field_simp [hL.ne']
      rw [harg, Real.sin_two_pi_sub]
    have hibp_y : ∫ z in (0 : ℝ)..L, (u' (L - z)) ^ 2 =
        -(lam1 * ∫ z in (0 : ℝ)..L, Real.sin (2 * Real.pi / L * z) * (u (L - z)) ^ 2) := by
      have h1 : ∫ z in (0 : ℝ)..L, (u' (L - z)) ^ 2 = ∫ z in (0 : ℝ)..L, (u' z) ^ 2 := by
        have := intervalIntegral.integral_comp_sub_left (fun t => (u' t) ^ 2) L (a := 0) (b := L)
        simpa using this
      have h2 : ∫ z in (0 : ℝ)..L, Real.sin (2 * Real.pi / L * z) * (u (L - z)) ^ 2 =
          -(∫ z in (0 : ℝ)..L, Real.sin (2 * Real.pi / L * z) * (u z) ^ 2) := by
        have := intervalIntegral.integral_comp_sub_left
          (fun t => Real.sin (2 * Real.pi / L * t) * (u t) ^ 2) L (a := 0) (b := L)
        simp only [sub_zero, sub_self, hsin_refl, neg_mul, intervalIntegral.integral_neg] at this
        linarith
      rw [h1, h2, hibp_x]; ring
    unfold CcExBMatrix matIntegral quadMat
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · -- (0, 0) entry
      have h1 : (fun z => u' z / u' 0 * (u' z / u' 0)) = fun z => (1 / (u' 0) ^ 2) * (u' z) ^ 2 := by
        funext z; ring
      have h2 : (fun z => u z / u' 0 * (q * (-(γ0 ^ 2 * p0 * v0 * lam1) / q *
          Real.sin (2 * Real.pi / L * z))) * (u z / u' 0)) =
          fun z => (-(γ0 ^ 2 * p0 * v0 * lam1) / (u' 0) ^ 2) *
            (Real.sin (2 * Real.pi / L * z) * (u z) ^ 2) := by
        funext z; field_simp [hq, hu'0.ne']
      rw [h1, h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hibp_x]
      field_simp [hγ0_pos.ne', hp0.ne', hv0.ne', hu'0.ne']
      ring
    · -- (1, 1) entry
      have hgoal1 : (fun z => u' (L - z) / u' L * (u' (L - z) / u' L)) =
          fun z => (1 / (u' L) ^ 2) * (u' (L - z)) ^ 2 := by funext z; ring
      have hgoal2 : (fun z => u (L - z) / -u' L * (q * (-(γ0 ^ 2 * p0 * v0 * lam1) / q *
          Real.sin (2 * Real.pi / L * z))) * (u (L - z) / -u' L)) =
          fun z => (-(γ0 ^ 2 * p0 * v0 * lam1) / (u' L) ^ 2) *
            (Real.sin (2 * Real.pi / L * z) * (u (L - z)) ^ 2) := by
        funext z; field_simp [hq, hu'L.ne']
      rw [hgoal1, hgoal2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          hibp_y]
      field_simp [hγ0_pos.ne', hp0.ne', hv0.ne', hu'L.ne']
      ring

private lemma quadMat_quadratic_bound (q d1 d2 w0 w1 : ℝ) :
    |q * (d1 * w0 ^ 2 - 2 * d2 * w0 * w1 - d1 * w1 ^ 2)| ≤
      |q| * quadrupoleStrength d1 d2 * (w0 ^ 2 + w1 ^ 2) := by
  rw [abs_mul, mul_assoc |q|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg q)
  unfold quadrupoleStrength
  have hcs : (d1 * (w0 ^ 2 - w1 ^ 2) - 2 * d2 * w0 * w1) ^ 2 ≤
      (d1 ^ 2 + d2 ^ 2) * (w0 ^ 2 + w1 ^ 2) ^ 2 := by
    have hid : (d1 ^ 2 + d2 ^ 2) * (w0 ^ 2 + w1 ^ 2) ^ 2 -
        (d1 * (w0 ^ 2 - w1 ^ 2) - 2 * d2 * w0 * w1) ^ 2 =
        (2 * d1 * w0 * w1 + d2 * (w0 ^ 2 - w1 ^ 2)) ^ 2 := by ring
    nlinarith [sq_nonneg (2 * d1 * w0 * w1 + d2 * (w0 ^ 2 - w1 ^ 2))]
  have hnn : 0 ≤ Real.sqrt (d1 ^ 2 + d2 ^ 2) * (w0 ^ 2 + w1 ^ 2) := by positivity
  have hsq : (Real.sqrt (d1 ^ 2 + d2 ^ 2) * (w0 ^ 2 + w1 ^ 2)) ^ 2 =
      (d1 ^ 2 + d2 ^ 2) * (w0 ^ 2 + w1 ^ 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have heq : d1 * w0 ^ 2 - 2 * d2 * w0 * w1 - d1 * w1 ^ 2 =
      d1 * (w0 ^ 2 - w1 ^ 2) - 2 * d2 * w0 * w1 := by ring
  rw [heq]
  nlinarith [abs_nonneg (d1 * (w0 ^ 2 - w1 ^ 2) - 2 * d2 * w0 * w1),
    sq_abs (d1 * (w0 ^ 2 - w1 ^ 2) - 2 * d2 * w0 * w1)]

private lemma dotProduct_matIntegral_mulVec
    {a b : ℝ} {F : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (v : Fin 2 → ℝ)
    (hF : ∀ i j, IntervalIntegrable (fun z => F z i j) volume a b) :
    dotProduct v (matIntegral F a b *ᵥ v) = ∫ z in a..b, dotProduct v (F z *ᵥ v) := by
  unfold matIntegral
  have h00 := (hF 0 0).const_mul (v 0 * v 0)
  have h01 := (hF 0 1).const_mul (v 0 * v 1)
  have h10 := (hF 1 0).const_mul (v 1 * v 0)
  have h11 := (hF 1 1).const_mul (v 1 * v 1)
  have hlhs : dotProduct v ((Matrix.of fun i j => ∫ z in a..b, F z i j) *ᵥ v) =
      (v 0 * v 0) * (∫ z in a..b, F z 0 0) + (v 0 * v 1) * (∫ z in a..b, F z 0 1) +
      (v 1 * v 0) * (∫ z in a..b, F z 1 0) + (v 1 * v 1) * (∫ z in a..b, F z 1 1) := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  rw [hlhs, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add h00 h01,
      ← intervalIntegral.integral_add (h00.add h01) h10,
      ← intervalIntegral.integral_add ((h00.add h01).add h10) h11]
  congr 1; funext z
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring

/-- Theorem 5.1(iii), Eq. `eq:Ebr_ceiling`: Parameter-free relativistic breakdown-length floor. -/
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
    Real.pi ^ 2 * (m * c ^ 2 / e) * γ0 * (γ0 ^ 2 - 1) ≤ Ebr * (z_i - z_o) ^ 2 / Rc := by
  have hγ0_pos : 0 < γ0 := by linarith
  set x0 := fun z => (X z *ᵥ v) 0
  set x1 := fun z => (X z *ᵥ v) 1
  set x0' := fun z => (X' z *ᵥ v) 0
  set x1' := fun z => (X' z *ᵥ v) 1
  have hx0 : ∀ z ∈ Icc z_o z_i, HasDerivAt x0 (x0' z) z := fun z hz => by
    have h := ((hX z hz 0 0).mul_const (v 0)).add ((hX z hz 0 1).mul_const (v 1))
    have hfun : (fun t => X t 0 0 * v 0 + X t 0 1 * v 1) = x0 := by
      funext t; simp [x0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hval : X' z 0 0 * v 0 + X' z 0 1 * v 1 = x0' z := by
      simp [x0', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [← hfun, ← hval]
    exact h
  have hx1 : ∀ z ∈ Icc z_o z_i, HasDerivAt x1 (x1' z) z := fun z hz => by
    have h := ((hX z hz 1 0).mul_const (v 0)).add ((hX z hz 1 1).mul_const (v 1))
    have hfun : (fun t => X t 1 0 * v 0 + X t 1 1 * v 1) = x1 := by
      funext t; simp [x1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hval : X' z 1 0 * v 0 + X' z 1 1 * v 1 = x1' z := by
      simp [x1', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [← hfun, ← hval]
    exact h
  have hx0_cont : ContinuousOn x0 (Icc z_o z_i) := fun z hz => (hx0 z hz).continuousAt.continuousWithinAt
  have hx1_cont : ContinuousOn x1 (Icc z_o z_i) := fun z hz => (hx1 z hz).continuousAt.continuousWithinAt
  have hx0'_cont : ContinuousOn x0' (Icc z_o z_i) := by
    have heq : x0' = fun z => X' z 0 0 * v 0 + X' z 0 1 * v 1 := by
      funext z; simp [x0', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq]; exact ((hX'_cont 0 0).mul_const _).add ((hX'_cont 0 1).mul_const _)
  have hx1'_cont : ContinuousOn x1' (Icc z_o z_i) := by
    have heq : x1' = fun z => X' z 1 0 * v 0 + X' z 1 1 * v 1 := by
      funext z; simp [x1', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq]; exact ((hX'_cont 1 0).mul_const _).add ((hX'_cont 1 1).mul_const _)
  have hX_c : ∀ i j, ContinuousOn (fun z => X z i j) (Icc z_o z_i) := fun i j z hz =>
    (hX z hz i j).continuousAt.continuousWithinAt
  have hterm1 : dotProduct v (((1 / 2 : ℝ) • matIntegral (fun z => (X' z)ᵀ * X' z) z_o z_i) *ᵥ v) =
      (1 / 2 : ℝ) * ∫ z in z_o..z_i, (x0' z ^ 2 + x1' z ^ 2) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_matIntegral_mulVec]
    · congr 1; congr 1; funext z
      simp [x0', x1', Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two]; ring
    · intro i j
      have hc : ContinuousOn (fun z => ((X' z)ᵀ * X' z) i j) (Icc z_o z_i) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
        exact ((hX'_cont 0 i).mul (hX'_cont 0 j)).add ((hX'_cont 1 i).mul (hX'_cont 1 j))
      exact hc.intervalIntegrable_of_Icc hzi.le
  have hterm2 : dotProduct v
      (((1 / (2 * γ0 ^ 2 * p0 * v0)) •
        matIntegral (fun z => (X z)ᵀ * (q • quadMat (d1 z) (d2 z)) * X z) z_o z_i) *ᵥ v) =
      (1 / (2 * γ0 ^ 2 * p0 * v0)) *
        ∫ z in z_o..z_i, q * (d1 z * x0 z ^ 2 - 2 * d2 z * x0 z * x1 z - d1 z * x1 z ^ 2) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_matIntegral_mulVec]
    · congr 1; congr 1; funext z
      simp [x0, x1, quadMat, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_two]; ring
    · intro i j
      have hc : ContinuousOn (fun z => ((X z)ᵀ * (q • quadMat (d1 z) (d2 z)) * X z) i j) (Icc z_o z_i) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
          quadMat, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact (((((hX_c 0 i).mul (hd1_cont.const_mul q)).add
            ((hX_c 1 i).mul ((hd2_cont.neg).const_mul q))).mul (hX_c 0 j)).add
          ((((hX_c 0 i).mul ((hd2_cont.neg).const_mul q)).add
            ((hX_c 1 i).mul ((hd1_cont.neg).const_mul q))).mul (hX_c 1 j)))
      exact hc.intervalIntegrable_of_Icc hzi.le
  unfold CcExBMatrix at hachrom
  rw [Matrix.add_mulVec, dotProduct_add, hterm1, hterm2] at hachrom
  -- Bound the electric term
  have hint_q : IntervalIntegrable
      (fun z => q * (d1 z * x0 z ^ 2 - 2 * d2 z * x0 z * x1 z - d1 z * x1 z ^ 2)) volume z_o z_i := by
    have hc : ContinuousOn
        (fun z => q * (d1 z * x0 z ^ 2 - 2 * d2 z * x0 z * x1 z - d1 z * x1 z ^ 2)) (Icc z_o z_i) :=
      (((hd1_cont.mul (hx0_cont.pow 2)).sub
        (((hd2_cont.const_mul 2).mul hx0_cont).mul hx1_cont)).sub
        (hd1_cont.mul (hx1_cont.pow 2))).const_mul q
    exact hc.intervalIntegrable_of_Icc hzi.le
  have hint_x2 : IntervalIntegrable (fun z => x0 z ^ 2 + x1 z ^ 2) volume z_o z_i :=
    ((hx0_cont.pow 2).add (hx1_cont.pow 2)).intervalIntegrable_of_Icc hzi.le
  have helec_bound : -(∫ z in z_o..z_i,
      q * (d1 z * x0 z ^ 2 - 2 * d2 z * x0 z * x1 z - d1 z * x1 z ^ 2)) ≤
      (e * Ebr / Rc) * ∫ z in z_o..z_i, (x0 z ^ 2 + x1 z ^ 2) := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hzi.le hint_q.neg (hint_x2.const_mul _) fun z hz => ?_
    have hqb := quadMat_quadratic_bound q (d1 z) (d2 z) (x0 z) (x1 z)
    rw [hq] at hqb
    have h1 := neg_le_abs (q * (d1 z * x0 z ^ 2 - 2 * d2 z * x0 z * x1 z - d1 z * x1 z ^ 2))
    have h2 : e * quadrupoleStrength (d1 z) (d2 z) * (x0 z ^ 2 + x1 z ^ 2) ≤
        e * (Ebr / Rc) * (x0 z ^ 2 + x1 z ^ 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hgE_bound z hz) he.le) (by positivity)
    linarith [show e * (Ebr / Rc) * (x0 z ^ 2 + x1 z ^ 2) =
      (e * Ebr / Rc) * (x0 z ^ 2 + x1 z ^ 2) by ring]
  have hkin_le : ∫ z in z_o..z_i, (x0' z ^ 2 + x1' z ^ 2) ≤
      (e * Ebr / (γ0 ^ 2 * p0 * v0 * Rc)) * ∫ z in z_o..z_i, (x0 z ^ 2 + x1 z ^ 2) := by
    have hden : 0 < γ0 ^ 2 * p0 * v0 := by positivity
    have h1 : (1 / 2 : ℝ) * ∫ z in z_o..z_i, (x0' z ^ 2 + x1' z ^ 2) ≤
        (1 / (2 * γ0 ^ 2 * p0 * v0)) *
          ((e * Ebr / Rc) * ∫ z in z_o..z_i, (x0 z ^ 2 + x1 z ^ 2)) := by
      have hm := mul_le_mul_of_nonneg_left helec_bound
        (by positivity : 0 ≤ 1 / (2 * γ0 ^ 2 * p0 * v0))
      linarith
    have hrew : (1 / (2 * γ0 ^ 2 * p0 * v0)) *
        ((e * Ebr / Rc) * ∫ z in z_o..z_i, (x0 z ^ 2 + x1 z ^ 2)) =
        (1 / 2 : ℝ) * ((e * Ebr / (γ0 ^ 2 * p0 * v0 * Rc)) *
          ∫ z in z_o..z_i, (x0 z ^ 2 + x1 z ^ 2)) := by ring
    linarith
  -- Apply 1D Dirichlet Poincare to x0 and x1
  have hp0_ineq := law3_poincare_1d_dirichlet hzi hx0 hx0'_cont
    (by simp [x0, hXzo]) (by simp [x0, hXzi])
  have hp1_ineq := law3_poincare_1d_dirichlet hzi hx1 hx1'_cont
    (by simp [x1, hXzo]) (by simp [x1, hXzi])
  have hpoinc : ∫ z in z_o..z_i, (x0 z ^ 2 + x1 z ^ 2) ≤
      ((z_i - z_o) / Real.pi) ^ 2 * ∫ z in z_o..z_i, (x0' z ^ 2 + x1' z ^ 2) := by
    have i0 : IntervalIntegrable (fun z => x0 z ^ 2) volume z_o z_i :=
      (hx0_cont.pow 2).intervalIntegrable_of_Icc hzi.le
    have i1 : IntervalIntegrable (fun z => x1 z ^ 2) volume z_o z_i :=
      (hx1_cont.pow 2).intervalIntegrable_of_Icc hzi.le
    have i0' : IntervalIntegrable (fun z => x0' z ^ 2) volume z_o z_i :=
      (hx0'_cont.pow 2).intervalIntegrable_of_Icc hzi.le
    have i1' : IntervalIntegrable (fun z => x1' z ^ 2) volume z_o z_i :=
      (hx1'_cont.pow 2).intervalIntegrable_of_Icc hzi.le
    rw [intervalIntegral.integral_add i0 i1, intervalIntegral.integral_add i0' i1']
    linarith
  have hkin_pos : 0 < ∫ z in z_o..z_i, (x0' z ^ 2 + x1' z ^ 2) := by
    have hv_sq_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      by_contra hle
      push Not at hle
      have h0 : v 0 = 0 := by nlinarith
      have h1 : v 1 = 0 := by nlinarith
      exact hv_ne (funext fun i => by fin_cases i <;> assumption)
    refine intervalIntegral.integral_pos hzi
      ((hx0'_cont.pow 2).add (hx1'_cont.pow 2))
      (fun z _ => by positivity)
      ⟨z_o, left_mem_Icc.mpr hzi.le, ?_⟩
    simpa [x0', x1', hX'zo] using hv_sq_pos
  have hchain : ∫ z in z_o..z_i, (x0' z ^ 2 + x1' z ^ 2) ≤
      (e * Ebr / (γ0 ^ 2 * p0 * v0 * Rc)) * ((z_i - z_o) / Real.pi) ^ 2 *
        ∫ z in z_o..z_i, (x0' z ^ 2 + x1' z ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hpoinc
      (by positivity : 0 ≤ e * Ebr / (γ0 ^ 2 * p0 * v0 * Rc))
    linarith
  have hratio : 1 ≤ (e * Ebr / (γ0 ^ 2 * p0 * v0 * Rc)) * ((z_i - z_o) / Real.pi) ^ 2 := by
    nlinarith
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hden_pos : 0 < γ0 ^ 2 * (p0 * v0) * Rc * Real.pi ^ 2 := by positivity
  have hclear : γ0 ^ 2 * (p0 * v0) * Rc * Real.pi ^ 2 ≤ e * Ebr * (z_i - z_o) ^ 2 := by
    have hrew : (e * Ebr / (γ0 ^ 2 * p0 * v0 * Rc)) * ((z_i - z_o) / Real.pi) ^ 2 =
        (e * Ebr * (z_i - z_o) ^ 2) / (γ0 ^ 2 * (p0 * v0) * Rc * Real.pi ^ 2) := by ring
    rw [hrew, one_le_div hden_pos] at hratio
    exact hratio
  rw [hrel] at hclear
  rw [le_div_iff₀ hRc]
  have hrew2 : Real.pi ^ 2 * (m * c ^ 2 / e) * γ0 * (γ0 ^ 2 - 1) * Rc =
      γ0 ^ 2 * ((γ0 ^ 2 - 1) / γ0 * (m * c ^ 2)) * Rc * Real.pi ^ 2 / e := by
    field_simp [he.ne', hγ0_pos.ne']
  rw [hrew2, div_le_iff₀ he]
  linarith

/-- Theorem 5.1(iv), Eq. `eq:UE_floor`: Stored electrostatic bore-energy floor. -/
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
      (m * c ^ 2 / e) ^ 2 * γ0 ^ 2 * (γ0 ^ 2 - 1) ^ 2 ≤ UE := by
  have hγ0_pos : 0 < γ0 := by linarith
  have hL : 0 < z_i - z_o := sub_pos.mpr hzi
  have hCSob_pos : 0 < CSob4 K0 := by unfold CSob4; positivity
  set x0 := fun z => (X z *ᵥ v) 0
  set x1 := fun z => (X z *ᵥ v) 1
  set x0' := fun z => (X' z *ᵥ v) 0
  set x1' := fun z => (X' z *ᵥ v) 1
  set gE := fun z => quadrupoleStrength (d1 z) (d2 z)
  have hx0_cont : ContinuousOn x0 (Icc z_o z_i) := by
    have heq : x0 = fun z => X z 0 0 * v 0 + X z 0 1 * v 1 := by
      funext z; simp [x0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hXc : ∀ i j, ContinuousOn (fun z => X z i j) (Icc z_o z_i) := fun i j z hz =>
      (hX z hz i j).continuousAt.continuousWithinAt
    rw [heq]; exact ((hXc 0 0).mul_const _).add ((hXc 0 1).mul_const _)
  have hx1_cont : ContinuousOn x1 (Icc z_o z_i) := by
    have heq : x1 = fun z => X z 1 0 * v 0 + X z 1 1 * v 1 := by
      funext z; simp [x1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hXc : ∀ i j, ContinuousOn (fun z => X z i j) (Icc z_o z_i) := fun i j z hz =>
      (hX z hz i j).continuousAt.continuousWithinAt
    rw [heq]; exact ((hXc 1 0).mul_const _).add ((hXc 1 1).mul_const _)
  have hx0'_cont : ContinuousOn x0' (Icc z_o z_i) := by
    have heq : x0' = fun z => X' z 0 0 * v 0 + X' z 0 1 * v 1 := by
      funext z; simp [x0', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq]; exact ((hX'_cont 0 0).mul_const _).add ((hX'_cont 0 1).mul_const _)
  have hx1'_cont : ContinuousOn x1' (Icc z_o z_i) := by
    have heq : x1' = fun z => X' z 1 0 * v 0 + X' z 1 1 * v 1 := by
      funext z; simp [x1', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq]; exact ((hX'_cont 1 0).mul_const _).add ((hX'_cont 1 1).mul_const _)
  have hgE_cont : ContinuousOn gE (Icc z_o z_i) :=
    ((hd1_cont.pow 2).add (hd2_cont.pow 2)).sqrt
  -- Extract ∫ ‖x'‖² ≤ (e / (γ0² p0 v0)) ∫ gE ‖x‖² from hachrom
  have hkin_le_gE : ∫ z in z_o..z_i, dotProduct (X' z *ᵥ v) (X' z *ᵥ v) ≤
      (e / (γ0 ^ 2 * p0 * v0)) * ∫ z in z_o..z_i, gE z * dotProduct (X z *ᵥ v) (X z *ᵥ v) := by
    have hX_c : ∀ i j, ContinuousOn (fun z => X z i j) (Icc z_o z_i) := fun i j z hz =>
      (hX z hz i j).continuousAt.continuousWithinAt
    have h1 : dotProduct v (((1 / 2 : ℝ) • matIntegral (fun z => (X' z)ᵀ * X' z) z_o z_i) *ᵥ v) =
        (1 / 2 : ℝ) * ∫ z in z_o..z_i, dotProduct (X' z *ᵥ v) (X' z *ᵥ v) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_matIntegral_mulVec]
      · congr 1; congr 1; funext z
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_two]; ring
      · intro i j
        have hc : ContinuousOn (fun z => ((X' z)ᵀ * X' z) i j) (Icc z_o z_i) := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
          exact ((hX'_cont 0 i).mul (hX'_cont 0 j)).add ((hX'_cont 1 i).mul (hX'_cont 1 j))
        exact hc.intervalIntegrable_of_Icc hzi.le
    have h2 : dotProduct v
        (((1 / (2 * γ0 ^ 2 * p0 * v0)) •
          matIntegral (fun z => (X z)ᵀ * (q • quadMat (d1 z) (d2 z)) * X z) z_o z_i) *ᵥ v) =
        (1 / (2 * γ0 ^ 2 * p0 * v0)) *
          ∫ z in z_o..z_i, q * (d1 z * x0 z ^ 2 - 2 * d2 z * x0 z * x1 z - d1 z * x1 z ^ 2) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_matIntegral_mulVec]
      · congr 1; congr 1; funext z
        simp [x0, x1, quadMat, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Matrix.transpose_apply, Fin.sum_univ_two]; ring
      · intro i j
        have hc : ContinuousOn (fun z => ((X z)ᵀ * (q • quadMat (d1 z) (d2 z)) * X z) i j) (Icc z_o z_i) := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
            quadMat, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          exact (((((hX_c 0 i).mul (hd1_cont.const_mul q)).add
              ((hX_c 1 i).mul ((hd2_cont.neg).const_mul q))).mul (hX_c 0 j)).add
            ((((hX_c 0 i).mul ((hd2_cont.neg).const_mul q)).add
              ((hX_c 1 i).mul ((hd1_cont.neg).const_mul q))).mul (hX_c 1 j)))
        exact hc.intervalIntegrable_of_Icc hzi.le
    unfold CcExBMatrix at hachrom
    rw [Matrix.add_mulVec, dotProduct_add, h1, h2] at hachrom
    have hint_q : IntervalIntegrable
        (fun z => q * (d1 z * x0 z ^ 2 - 2 * d2 z * x0 z * x1 z - d1 z * x1 z ^ 2)) volume z_o z_i :=
      ((((hd1_cont.mul (hx0_cont.pow 2)).sub
        (((hd2_cont.const_mul 2).mul hx0_cont).mul hx1_cont)).sub
        (hd1_cont.mul (hx1_cont.pow 2))).const_mul q).intervalIntegrable_of_Icc hzi.le
    have hint_rhs : IntervalIntegrable
        (fun z => e * (gE z * dotProduct (X z *ᵥ v) (X z *ᵥ v))) volume z_o z_i := by
      have hc : ContinuousOn (fun z => dotProduct (X z *ᵥ v) (X z *ᵥ v)) (Icc z_o z_i) := by
        have : (fun z => dotProduct (X z *ᵥ v) (X z *ᵥ v)) = fun z => x0 z ^ 2 + x1 z ^ 2 := by
          funext z; simp [x0, x1, dotProduct, Fin.sum_univ_two]; ring
        rw [this]; exact (hx0_cont.pow 2).add (hx1_cont.pow 2)
      exact ((hgE_cont.mul hc).const_mul e).intervalIntegrable_of_Icc hzi.le
    have hneg_le : -(∫ z in z_o..z_i,
        q * (d1 z * x0 z ^ 2 - 2 * d2 z * x0 z * x1 z - d1 z * x1 z ^ 2)) ≤
        e * ∫ z in z_o..z_i, gE z * dotProduct (X z *ᵥ v) (X z *ᵥ v) := by
      rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hzi.le hint_q.neg hint_rhs fun z _ => ?_
      have hqb := quadMat_quadratic_bound q (d1 z) (d2 z) (x0 z) (x1 z)
      rw [hq] at hqb
      have hdp : dotProduct (X z *ᵥ v) (X z *ᵥ v) = x0 z ^ 2 + x1 z ^ 2 := by
        simp [x0, x1, dotProduct, Fin.sum_univ_two]; ring
      rw [hdp]
      linarith [neg_le_abs (q * (d1 z * x0 z ^ 2 - 2 * d2 z * x0 z * x1 z - d1 z * x1 z ^ 2))]
    have hm := mul_le_mul_of_nonneg_left hneg_le
      (by positivity : 0 ≤ 1 / (2 * γ0 ^ 2 * p0 * v0))
    have hrew : (1 / (2 * γ0 ^ 2 * p0 * v0)) *
        (e * ∫ z in z_o..z_i, gE z * dotProduct (X z *ᵥ v) (X z *ᵥ v)) =
        (1 / 2 : ℝ) * ((e / (γ0 ^ 2 * p0 * v0)) *
          ∫ z in z_o..z_i, gE z * dotProduct (X z *ᵥ v) (X z *ᵥ v)) := by ring
    linarith
  -- Cauchy–Schwarz on [z_o, z_i]: (∫ gE * ‖x‖²)² ≤ (∫ gE²) * (∫ ‖x‖⁴)
  have hcs : (∫ z in z_o..z_i, gE z * dotProduct (X z *ᵥ v) (X z *ᵥ v)) ^ 2 ≤
      (∫ z in z_o..z_i, (gE z) ^ 2) * ∫ z in z_o..z_i, (dotProduct (X z *ᵥ v) (X z *ᵥ v)) ^ 2 := by
    have hc_x2 : ContinuousOn (fun z => dotProduct (X z *ᵥ v) (X z *ᵥ v)) (Icc z_o z_i) := by
      have : (fun z => dotProduct (X z *ᵥ v) (X z *ᵥ v)) = fun z => x0 z ^ 2 + x1 z ^ 2 := by
        funext z; simp [x0, x1, dotProduct, Fin.sum_univ_two]; ring
      rw [this]; exact (hx0_cont.pow 2).add (hx1_cont.pow 2)
    have iA : IntervalIntegrable (fun z => (gE z) ^ 2) volume z_o z_i :=
      (hgE_cont.pow 2).intervalIntegrable_of_Icc hzi.le
    have iB : IntervalIntegrable (fun z => (dotProduct (X z *ᵥ v) (X z *ᵥ v)) ^ 2) volume z_o z_i :=
      (hc_x2.pow 2).intervalIntegrable_of_Icc hzi.le
    have iAB : IntervalIntegrable (fun z => gE z * dotProduct (X z *ᵥ v) (X z *ᵥ v)) volume z_o z_i :=
      (hgE_cont.mul hc_x2).intervalIntegrable_of_Icc hzi.le
    have hq_nn : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ z in z_o..z_i, (gE z) ^ 2) -
        2 * t * (∫ z in z_o..z_i, gE z * dotProduct (X z *ᵥ v) (X z *ᵥ v)) +
        ∫ z in z_o..z_i, (dotProduct (X z *ᵥ v) (X z *ᵥ v)) ^ 2 := by
      intro t
      have hnn : 0 ≤ ∫ z in z_o..z_i, (t * gE z - dotProduct (X z *ᵥ v) (X z *ᵥ v)) ^ 2 :=
        intervalIntegral.integral_nonneg hzi.le fun _ _ => sq_nonneg _
      have hexp : ∀ z, (t * gE z - dotProduct (X z *ᵥ v) (X z *ᵥ v)) ^ 2 =
          t ^ 2 * (gE z) ^ 2 - 2 * t * (gE z * dotProduct (X z *ᵥ v) (X z *ᵥ v)) +
          (dotProduct (X z *ᵥ v) (X z *ᵥ v)) ^ 2 := fun z => by ring
      simp_rw [hexp] at hnn
      rw [intervalIntegral.integral_add ((iA.const_mul (t ^ 2)).sub (iAB.const_mul (2 * t))) iB,
          intervalIntegral.integral_sub (iA.const_mul (t ^ 2)) (iAB.const_mul (2 * t)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
      exact hnn
    set A := ∫ z in z_o..z_i, (gE z) ^ 2
    set B := ∫ z in z_o..z_i, gE z * dotProduct (X z *ᵥ v) (X z *ᵥ v)
    set C := ∫ z in z_o..z_i, (dotProduct (X z *ᵥ v) (X z *ᵥ v)) ^ 2
    have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hzi.le fun _ _ => sq_nonneg _
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hne
        have := hq_nn ((C + 1) / (2 * B))
        rw [hA0, mul_zero, zero_sub] at this
        have hsimpl : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hne]
        linarith
      rw [hB0, hA0]; norm_num
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have := hq_nn (B / A)
      have hsimpl : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
        field_simp [hA_pos.ne']; ring
      rw [hsimpl] at this
      have := (div_le_iff₀ hA_pos).mp (sub_nonneg.mp this)
      linarith
  have hkin_pos : 0 < ∫ z in z_o..z_i, dotProduct (X' z *ᵥ v) (X' z *ᵥ v) := by
    have hv_sq_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      by_contra hle
      push Not at hle
      have h0 : v 0 = 0 := by nlinarith
      have h1 : v 1 = 0 := by nlinarith
      exact hv_ne (funext fun i => by fin_cases i <;> assumption)
    have heq : (fun z => dotProduct (X' z *ᵥ v) (X' z *ᵥ v)) = fun z => x0' z ^ 2 + x1' z ^ 2 := by
      funext z; simp [x0', x1', dotProduct, Fin.sum_univ_two]; ring
    rw [heq]
    refine intervalIntegral.integral_pos hzi
      ((hx0'_cont.pow 2).add (hx1'_cont.pow 2))
      (fun _ _ => by positivity)
      ⟨z_o, left_mem_Icc.mpr hzi.le, ?_⟩
    simpa [x0', x1', hX'zo] using hv_sq_pos
  have hsq_kin : (∫ z in z_o..z_i, dotProduct (X' z *ᵥ v) (X' z *ᵥ v)) ^ 2 ≤
      (e / (γ0 ^ 2 * p0 * v0)) ^ 2 *
        ((∫ z in z_o..z_i, (gE z) ^ 2) *
          (CSob4 K0 * (z_i - z_o) ^ 3 *
            (∫ z in z_o..z_i, dotProduct (X' z *ᵥ v) (X' z *ᵥ v)) ^ 2)) := by
    have h1 := pow_le_pow_left₀ hkin_pos.le hkin_le_gE 2
    rw [mul_pow] at h1
    have hgE_nn : 0 ≤ ∫ z in z_o..z_i, (gE z) ^ 2 :=
      intervalIntegral.integral_nonneg hzi.le fun _ _ => sq_nonneg _
    have h2 := le_trans hcs (mul_le_mul_of_nonneg_left hSob hgE_nn)
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  have hkin2_pos : 0 < (∫ z in z_o..z_i, dotProduct (X' z *ᵥ v) (X' z *ᵥ v)) ^ 2 :=
    sq_pos_of_pos hkin_pos
  have hgE2_ge : (γ0 ^ 2 * (p0 * v0)) ^ 2 / (e ^ 2 * CSob4 K0 * (z_i - z_o) ^ 3) ≤
      ∫ z in z_o..z_i, (gE z) ^ 2 := by
    have h1 : 1 ≤ (e / (γ0 ^ 2 * p0 * v0)) ^ 2 * (CSob4 K0 * (z_i - z_o) ^ 3) *
        ∫ z in z_o..z_i, (gE z) ^ 2 := by
      have : 1 * (∫ z in z_o..z_i, dotProduct (X' z *ᵥ v) (X' z *ᵥ v)) ^ 2 ≤
          ((e / (γ0 ^ 2 * p0 * v0)) ^ 2 * (CSob4 K0 * (z_i - z_o) ^ 3) *
            ∫ z in z_o..z_i, (gE z) ^ 2) *
          (∫ z in z_o..z_i, dotProduct (X' z *ᵥ v) (X' z *ᵥ v)) ^ 2 := by
        linarith
      exact le_of_mul_le_mul_right this hkin2_pos
    have hden : 0 < (e / (γ0 ^ 2 * p0 * v0)) ^ 2 * (CSob4 K0 * (z_i - z_o) ^ 3) := by positivity
    have h2 := (div_le_iff₀' hden).mpr h1
    refine le_trans (le_of_eq ?_) h2
    field_simp [he.ne', hγ0_pos.ne', hp0.ne', hv0.ne', hCSob_pos.ne', hL.ne']
  refine le_trans ?_ hUE_bore
  have hmul := mul_le_mul_of_nonneg_left hgE2_ge
    (by positivity : 0 ≤ Real.pi * eps0 * Rc ^ 4 / 4)
  refine le_trans (le_of_eq ?_) hmul
  rw [hrel]
  field_simp [he.ne', hγ0_pos.ne', hCSob_pos.ne', hL.ne']

/-- Theorem 5.1(v), Eq. `eq:Ebr_decel`: Varying-potential deceleration extension. -/
theorem law3_varying_potential_floor
    {z_o z_i e m c γmin γmax βmin βmax Ebr Rc : ℝ}
    (hzi : z_o < z_i) (he : 0 < e) (hm : 0 < m) (hc : 0 < c)
    (hγmin : 1 < γmin) (hγle : γmin ≤ γmax)
    (hβmin : 0 < βmin) (hβle : βmin ≤ βmax) (hEbr : 0 ≤ Ebr) (hRc : 0 < Rc)
    {x0 x1 x0' x1' : ℝ → ℝ}
    (hx0 : ∀ z ∈ Icc z_o z_i, HasDerivAt x0 (x0' z) z)
    (hx1 : ∀ z ∈ Icc z_o z_i, HasDerivAt x1 (x1' z) z)
    (hx0'_cont : ContinuousOn x0' (Icc z_o z_i))
    (hx1'_cont : ContinuousOn x1' (Icc z_o z_i))
    (hx0_zo : x0 z_o = 0) (hx0_zi : x0 z_i = 0)
    (hx1_zo : x1 z_o = 0) (hx1_zi : x1 z_i = 0)
    (hnondeg : x0' z_o ^ 2 + x1' z_o ^ 2 ≠ 0)
    (hvar_achrom :
      ((6 * γmax ^ 2 - 1) / (6 * γmax ^ 2) * (e / (βmax * c))) *
        (∫ z in z_o..z_i, x0' z ^ 2 + x1' z ^ 2) ≤
      (e ^ 2 * Ebr / (γmin * (γmin ^ 2 - 1) * m * c ^ 2 * (βmin * c) * Rc)) *
        (∫ z in z_o..z_i, x0 z ^ 2 + x1 z ^ 2)) :
    Real.pi ^ 2 * ((6 * γmax ^ 2 - 1) / (6 * γmax ^ 2)) * (βmin / βmax) *
      (m * c ^ 2 / e) * γmin * (γmin ^ 2 - 1) ≤ Ebr * (z_i - z_o) ^ 2 / Rc := by
  have hx0_cont : ContinuousOn x0 (Icc z_o z_i) := fun z hz => (hx0 z hz).continuousAt.continuousWithinAt
  have hx1_cont : ContinuousOn x1 (Icc z_o z_i) := fun z hz => (hx1 z hz).continuousAt.continuousWithinAt
  have hp0 := law3_poincare_1d_dirichlet hzi hx0 hx0'_cont hx0_zo hx0_zi
  have hp1 := law3_poincare_1d_dirichlet hzi hx1 hx1'_cont hx1_zo hx1_zi
  have hpoinc : ∫ z in z_o..z_i, (x0 z ^ 2 + x1 z ^ 2) ≤
      ((z_i - z_o) / Real.pi) ^ 2 * ∫ z in z_o..z_i, (x0' z ^ 2 + x1' z ^ 2) := by
    have i0 : IntervalIntegrable (fun z => x0 z ^ 2) volume z_o z_i :=
      (hx0_cont.pow 2).intervalIntegrable_of_Icc hzi.le
    have i1 : IntervalIntegrable (fun z => x1 z ^ 2) volume z_o z_i :=
      (hx1_cont.pow 2).intervalIntegrable_of_Icc hzi.le
    have i0' : IntervalIntegrable (fun z => x0' z ^ 2) volume z_o z_i :=
      (hx0'_cont.pow 2).intervalIntegrable_of_Icc hzi.le
    have i1' : IntervalIntegrable (fun z => x1' z ^ 2) volume z_o z_i :=
      (hx1'_cont.pow 2).intervalIntegrable_of_Icc hzi.le
    rw [intervalIntegral.integral_add i0 i1, intervalIntegral.integral_add i0' i1']
    linarith
  have hkin_pos : 0 < ∫ z in z_o..z_i, (x0' z ^ 2 + x1' z ^ 2) := by
    refine intervalIntegral.integral_pos hzi
      ((hx0'_cont.pow 2).add (hx1'_cont.pow 2))
      (fun _ _ => by positivity)
      ⟨z_o, left_mem_Icc.mpr hzi.le, lt_of_le_of_ne (by positivity) (Ne.symm hnondeg)⟩
  have hγmin_pos : 0 < γmin := by linarith
  have hγmin2 : 0 < γmin ^ 2 - 1 := by nlinarith
  have hγmax_pos : 0 < γmax := by linarith
  have hβmax_pos : 0 < βmax := by linarith
  have hcoef_nn : 0 ≤ e ^ 2 * Ebr / (γmin * (γmin ^ 2 - 1) * m * c ^ 2 * (βmin * c) * Rc) := by
    positivity
  have hcomb : ((6 * γmax ^ 2 - 1) / (6 * γmax ^ 2) * (e / (βmax * c))) *
      (∫ z in z_o..z_i, x0' z ^ 2 + x1' z ^ 2) ≤
      ((e ^ 2 * Ebr / (γmin * (γmin ^ 2 - 1) * m * c ^ 2 * (βmin * c) * Rc)) *
        ((z_i - z_o) / Real.pi) ^ 2) *
      (∫ z in z_o..z_i, x0' z ^ 2 + x1' z ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hpoinc hcoef_nn
    linarith
  have hcancel := le_of_mul_le_mul_right hcomb hkin_pos
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  rw [le_div_iff₀ hRc]
  have hpos_den : 0 < γmin * (γmin ^ 2 - 1) * m * c ^ 2 * (βmin * c) * Rc * Real.pi ^ 2 := by
    positivity
  have hclear := mul_le_mul_of_nonneg_right hcancel hpos_den.le
  have hlhs_eq : (6 * γmax ^ 2 - 1) / (6 * γmax ^ 2) * (e / (βmax * c)) *
      (γmin * (γmin ^ 2 - 1) * m * c ^ 2 * (βmin * c) * Rc * Real.pi ^ 2) =
      e ^ 2 * (Real.pi ^ 2 * ((6 * γmax ^ 2 - 1) / (6 * γmax ^ 2)) * (βmin / βmax) *
        (m * c ^ 2 / e) * γmin * (γmin ^ 2 - 1) * Rc) := by
    field_simp [he.ne', hc.ne', hβmax_pos.ne', hγmax_pos.ne']
  have hrhs_eq : e ^ 2 * Ebr / (γmin * (γmin ^ 2 - 1) * m * c ^ 2 * (βmin * c) * Rc) *
      ((z_i - z_o) / Real.pi) ^ 2 *
      (γmin * (γmin ^ 2 - 1) * m * c ^ 2 * (βmin * c) * Rc * Real.pi ^ 2) =
      e ^ 2 * (Ebr * (z_i - z_o) ^ 2) := by
    field_simp [hγmin_pos.ne', hγmin2.ne', hm.ne', hc.ne', hβmin.ne', hRc.ne', Real.pi_ne_zero]
  rw [hlhs_eq, hrhs_eq] at hclear
  exact le_of_mul_le_mul_left hclear (sq_pos_of_pos he)

end ChargedParticleOptics
