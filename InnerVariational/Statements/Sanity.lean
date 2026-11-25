/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import InnerVariational.Registry.FreeBoundary
public import InnerVariational.Monotonicity.HighestDensity
public import InnerVariational.Singular.Density
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Non-vacuity check: model solutions

A sanity check of the definitions, not a theorem of the paper. The one-dimensional solutions of
[K–W, §3.1], extended to `ℝⁿ`: the half-plane solution `u = (y_1)⁺`, the blow-up at regular free
boundary points, and the two-plane solution `u = |y_1|`, a "multiplicity 2" point, each with
`χ = χ_{u>0}`, are variational solutions on `ℝⁿ` with constant `1`; `Σ^H` excludes the
half-plane point `0` and contains the two-plane point `0`; and `H_0(α(n)|y_1|; r) = 1` for every
`r > 0` (`model_cases`).

This guards against a vacuous definition of variational solution (the domain-variation identity,
the Lipschitz bound and the other conditions are met by two explicit, genuinely different
solutions, neither differentiable on its free boundary), a trivial `Σ^H`, and a wrong
normalization of `α(n)` or of the sphere integrals in `H`.

Proof: both model functions are classical solutions of the one-phase problem on `ℝⁿ` (harmonic and
linear where positive, free boundary the hyperplane `{y_1 = 0}`, unit slope on each positive
side), so classical solutions being variational solutions
(`Registry.IsClassicalSolution.isVariationalSolution`) gives the first two items. Membership in
`Σ^H` is decided with the density characterization (`mem_sigmaH_iff_tendsto_volume`): the density
of `{χ = 1}` at `0` is `1/2` for the half-plane (reflection symmetry) and `1` for the two-plane
solution (the hyperplane is Lebesgue-null). The normalization of `α(n)` is a scaling computation
with the sphere integral.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped NNReal ENNReal RealInnerProductSpace Laplacian

namespace InnerVariational.Sanity

variable {n : ℕ} [NeZero n]

/-- The half-plane solution `u(y) = max(y_1, 0)`. -/
def halfPlaneSolution (n : ℕ) [NeZero n] : Rn n → ℝ :=
  fun y => max (y 0) 0

/-- The two-plane solution `u(y) = |y_1|`. -/
def twoPlaneSolution (n : ℕ) [NeZero n] : Rn n → ℝ :=
  fun y => |y 0|

/-- The coordinate function `y ↦ y_1`. -/
abbrev coord (n : ℕ) [NeZero n] : Rn n → ℝ := fun y => y (0 : Fin n)

/-- The unit vector `e_1`. -/
def en (n : ℕ) [NeZero n] : Rn n := EuclideanSpace.single (0 : Fin n) 1

theorem en_apply : en n (0 : Fin n) = 1 := by
  simp [en]

theorem norm_en : ‖en n‖ = 1 := by
  simp [en]

theorem coord_eq_inner (y : Rn n) : coord n y = ⟪en n, y⟫ := by
  simp [en, EuclideanSpace.inner_single_left]

theorem coord_add_smul (x : Rn n) (t : ℝ) (v : Rn n) :
    coord n (x + t • v) = coord n x + t * coord n v := by
  simp [coord]

theorem hasGradientAt_coord (x : Rn n) : HasGradientAt (coord n) (en n) x := by
  have hfun : coord n = fun y => ⟪en n, y⟫ := funext coord_eq_inner
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  convert (innerSL ℝ (en n)).hasFDerivAt using 1 <;> rfl

theorem gradient_coord (x : Rn n) : gradient (coord n) x = en n :=
  (hasGradientAt_coord x).gradient

theorem contDiff_coord : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (coord n) :=
  (EuclideanSpace.proj (0 : Fin n) : Rn n →L[ℝ] ℝ).contDiff

theorem continuous_coord : Continuous (coord n) :=
  (EuclideanSpace.proj (0 : Fin n) : Rn n →L[ℝ] ℝ).continuous

theorem lipschitzWith_coord : LipschitzWith 1 (coord n) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  have := PiLp.norm_apply_le (x - y) (0 : Fin n)
  simpa [coord, Real.norm_eq_abs] using this

theorem harmonicAt_coord (x : Rn n) : HarmonicAt (coord n) x := by
  have hfun : coord n = ⇑(innerSL ℝ (en n)) := funext fun y => by
    rw [coord_eq_inner]
    rfl
  have hfd : fderiv ℝ (coord n) = fun _ => innerSL ℝ (en n) := by
    funext w
    rw [hfun]
    exact (innerSL ℝ (en n)).fderiv
  have h2 : ∀ z, iteratedFDeriv ℝ 2 (coord n) z = 0 := by
    intro z
    ext m
    rw [iteratedFDeriv_two_apply, hfd, fderiv_const_apply]
    simp
  refine ⟨(EuclideanSpace.proj (0 : Fin n) : Rn n →L[ℝ] ℝ).contDiff.contDiffAt,
    Eventually.of_forall fun y => ?_⟩
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp [h2]

theorem isOpenMap_coord : IsOpenMap (coord n) :=
  (EuclideanSpace.proj (0 : Fin n) : Rn n →L[ℝ] ℝ).isOpenMap fun t =>
    ⟨t • en n, by simp [en]⟩

theorem frontier_coord_preimage (s : Set ℝ) :
    frontier (coord n ⁻¹' s) = coord n ⁻¹' frontier s :=
  (isOpenMap_coord.preimage_frontier_eq_frontier_preimage continuous_coord s).symm

/-- The hyperplane `{y_1 = 0}` is Lebesgue-null. -/
theorem volume_hyperplane : volume (coord n ⁻¹' {0}) = 0 := by
  have hker : coord n ⁻¹' {0} =
      (LinearMap.ker (EuclideanSpace.proj (0 : Fin n) : Rn n →L[ℝ] ℝ).toLinearMap :
        Set (Rn n)) := by
    ext y
    simp [coord]
  rw [hker]
  refine Measure.addHaar_submodule volume _ fun htop => ?_
  have : en n ∈ LinearMap.ker (EuclideanSpace.proj (0 : Fin n) : Rn n →L[ℝ] ℝ).toLinearMap := by
    rw [htop]
    trivial
  simp [en] at this

/-! ### The free boundary condition along `± e_1` -/

theorem inward_point (x : Rn n) (hx : coord n x = 0) (s t : ℝ) :
    coord n (x + t • (s * ‖gradient (coord n) x‖⁻¹) • gradient (coord n) x) = t * s := by
  rw [gradient_coord, norm_en, inv_one, mul_one, coord_add_smul, hx]
  simp [coord, en]

/-! ### The half-plane solution -/

theorem halfPlane_eq : halfPlaneSolution n = fun y => max (coord n y) 0 := rfl

theorem posSet_halfPlane : {y | 0 < halfPlaneSolution n y} = coord n ⁻¹' Ioi 0 := by
  ext y
  simp [halfPlaneSolution, coord]

theorem frontier_halfPlane : frontier {y | 0 < halfPlaneSolution n y} = coord n ⁻¹' {0} := by
  rw [posSet_halfPlane, frontier_coord_preimage, frontier_Ioi]

theorem isClassicalSolution_halfPlane :
    IsClassicalSolution univ (halfPlaneSolution n) where
  isOpen := isOpen_univ
  lipschitzOnWith := ⟨1, (lipschitzWith_coord.max_const 0).lipschitzOnWith⟩
  nonneg _ _ := le_max_right _ _
  harmonicAt x _ hx := by
    have hx' : 0 < coord n x := by simpa [halfPlaneSolution, coord] using hx
    refine (harmonicAt_congr_nhds ?_).2 (harmonicAt_coord x)
    filter_upwards [(isOpen_lt continuous_const continuous_coord).mem_nhds hx'] with y hy
    exact max_eq_left hy.le
  free_boundary x hx := by
    have hx0 : coord n x = 0 := by
      have := hx.2
      rwa [frontier_halfPlane] at this
    refine ⟨1, one_pos, coord n, contDiff_coord, ?_, ?_, ?_⟩
    · rw [gradient_coord, ← norm_ne_zero_iff, norm_en]
      exact one_ne_zero
    · rw [frontier_halfPlane]
      rfl
    · rintro s (rfl | rfl) hpos
      · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_)
        simp only [halfPlane_eq, inward_point x hx0, mul_one, hx0, max_self, sub_zero,
          max_eq_left ht.le]
        exact (div_self ht.ne').symm
      · exfalso
        obtain ⟨t, h1, ht⟩ := (hpos.and self_mem_nhdsWithin).exists
        simp only [halfPlane_eq, inward_point x hx0] at h1
        rw [max_eq_right (by have : (0 : ℝ) < t := ht; linarith)] at h1
        exact lt_irrefl _ h1

theorem isVariationalSolution_halfPlane :
    IsVariationalSolution univ 1 (halfPlaneSolution n)
      (posIndicator (halfPlaneSolution n)) :=
  Registry.IsClassicalSolution.isVariationalSolution isClassicalSolution_halfPlane
    (lipschitzWith_coord.max_const 0).lipschitzOnWith

/-! ### The two-plane solution -/

theorem twoPlane_eq : twoPlaneSolution n = fun y => |coord n y| := rfl

theorem posSet_twoPlane : {y | 0 < twoPlaneSolution n y} = coord n ⁻¹' {0}ᶜ := by
  ext y
  simp [twoPlaneSolution, coord]

theorem frontier_twoPlane : frontier {y | 0 < twoPlaneSolution n y} = coord n ⁻¹' {0} := by
  rw [posSet_twoPlane, frontier_coord_preimage, frontier_compl, frontier, closure_singleton,
    interior_singleton, sdiff_empty]

theorem lipschitzWith_twoPlane : LipschitzWith 1 (twoPlaneSolution n) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [NNReal.coe_one, one_mul, twoPlane_eq, Real.dist_eq]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  simpa [Real.dist_eq] using lipschitzWith_coord.dist_le_mul x y

theorem isClassicalSolution_twoPlane :
    IsClassicalSolution univ (twoPlaneSolution n) where
  isOpen := isOpen_univ
  lipschitzOnWith := ⟨1, lipschitzWith_twoPlane.lipschitzOnWith⟩
  nonneg _ _ := abs_nonneg _
  harmonicAt x _ hx := by
    have hx' : coord n x ≠ 0 := by simpa [twoPlaneSolution, coord] using hx
    rcases hx'.lt_or_gt with hneg | hpos
    · refine (harmonicAt_congr_nhds ?_).2 (harmonicAt_coord x).neg
      filter_upwards [(isOpen_lt continuous_coord continuous_const).mem_nhds hneg] with y hy
      exact abs_of_neg hy
    · refine (harmonicAt_congr_nhds ?_).2 (harmonicAt_coord x)
      filter_upwards [(isOpen_lt continuous_const continuous_coord).mem_nhds hpos] with y hy
      exact abs_of_pos hy
  free_boundary x hx := by
    have hx0 : coord n x = 0 := by
      have := hx.2
      rwa [frontier_twoPlane] at this
    refine ⟨1, one_pos, coord n, contDiff_coord, ?_, ?_, ?_⟩
    · rw [gradient_coord, ← norm_ne_zero_iff, norm_en]
      exact one_ne_zero
    · rw [frontier_twoPlane]
      rfl
    · rintro s hs -
      refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_)
      simp only [twoPlane_eq, inward_point x hx0, hx0, abs_zero, sub_zero]
      rcases hs with rfl | rfl
      · rw [mul_one, abs_of_pos ht, div_self ht.ne']
      · rw [mul_neg_one, abs_neg, abs_of_pos ht, div_self ht.ne']

theorem isVariationalSolution_twoPlane :
    IsVariationalSolution univ 1 (twoPlaneSolution n)
      (posIndicator (twoPlaneSolution n)) :=
  Registry.IsClassicalSolution.isVariationalSolution isClassicalSolution_twoPlane
    lipschitzWith_twoPlane.lipschitzOnWith

/-! ### `Σ^H` at the origin -/

omit [NeZero n] in
theorem setOf_posIndicator_eq_one (u : Rn n → ℝ) :
    {y | posIndicator u y = 1} = {y | 0 < u y} := by
  ext y
  by_cases h : 0 < u y <;> simp [posIndicator, h]

/-- The half-space `{y_n > 0}` fills half of every ball centred on the hyperplane. -/
theorem volume_half {r : ℝ} (hr : 0 < r) :
    volume (coord n ⁻¹' Ioi 0 ∩ ball (0 : Rn n) r) / volume (ball (0 : Rn n) r) = 2⁻¹ := by
  set P := coord n ⁻¹' Ioi 0 with hP
  set N := coord n ⁻¹' Iio 0 with hN
  set B := ball (0 : Rn n) r with hB
  have hPm : MeasurableSet P := measurableSet_Ioi.preimage continuous_coord.measurable
  have h1 : volume (B ∩ P) + volume (B \ P) = volume B := measure_inter_add_sdiff B hPm
  have h2 : volume (B \ P) = volume (B ∩ N) := by
    have hset : (B \ P) \ coord n ⁻¹' {0} = B ∩ N := by
      ext y
      simp only [hP, hN, hB, Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_Ioi, mem_Iio,
        mem_singleton_iff, not_lt]
      constructor
      · rintro ⟨⟨hb, hle⟩, hne⟩
        exact ⟨hb, lt_of_le_of_ne hle hne⟩
      · rintro ⟨hb, hlt⟩
        exact ⟨⟨hb, hlt.le⟩, hlt.ne⟩
    rw [← hset, measure_sdiff_null volume_hyperplane]
  have h3 : volume (B ∩ N) = volume (B ∩ P) := by
    have hpre : (LinearIsometryEquiv.neg ℝ : Rn n ≃ₗᵢ[ℝ] Rn n) ⁻¹' (B ∩ P) = B ∩ N := by
      ext y
      simp [hP, hN, hB, coord]
    rw [← hpre, (LinearIsometryEquiv.neg ℝ : Rn n ≃ₗᵢ[ℝ] Rn n).measurePreserving.measure_preimage
      (measurableSet_ball.inter hPm).nullMeasurableSet]
  set a := volume (B ∩ P) with ha
  have hBa : volume B = 2 * a := by rw [← h1, h2, h3, two_mul]
  have hB0 : volume B ≠ 0 := (measure_ball_pos volume _ hr).ne'
  have ha0 : a ≠ 0 := fun h => hB0 (by rw [hBa, h, mul_zero])
  have hatop : a ≠ ⊤ := ne_top_of_le_ne_top measure_ball_lt_top.ne
    (measure_mono inter_subset_left)
  rw [inter_comm, ← ha, hBa, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl two_ne_zero)
    (Or.inl (by norm_num)), mul_assoc, ENNReal.inv_mul_cancel ha0 hatop, mul_one]

theorem zero_notMem_sigmaH_halfPlane :
    (0 : Rn n) ∉ sigmaH univ (halfPlaneSolution n)
      (posIndicator (halfPlaneSolution n)) := by
  intro h0
  obtain ⟨-, -, -, hlim⟩ := isVariationalSolution_halfPlane.mem_sigmaH_iff_tendsto_volume.1 h0
  rw [setOf_posIndicator_eq_one, posSet_halfPlane] at hlim
  have hhalf : Tendsto (fun r => volume (coord n ⁻¹' Ioi 0 ∩ ball (0 : Rn n) r) /
      volume (ball (0 : Rn n) r)) (𝓝[>] 0) (𝓝 2⁻¹) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r hr => (volume_half hr).symm)
  have h12 := tendsto_nhds_unique hlim hhalf
  have : (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.2 (by norm_num)
  exact this.ne h12.symm

theorem zero_mem_sigmaH_twoPlane :
    (0 : Rn n) ∈ sigmaH univ (twoPlaneSolution n)
      (posIndicator (twoPlaneSolution n)) := by
  refine isVariationalSolution_twoPlane.mem_sigmaH_iff_tendsto_volume.2
    ⟨mem_univ _, ?_, by simp [twoPlaneSolution], ?_⟩
  · apply frontier_subset_closure
    rw [frontier_twoPlane]
    simp [coord]
  · rw [setOf_posIndicator_eq_one, posSet_twoPlane]
    refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) => ?_)
    dsimp only
    rw [preimage_compl, inter_comm, ← sdiff_eq, measure_sdiff_null volume_hyperplane,
      ENNReal.div_self (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne]

/-! ### The normalization of `α(n)` -/

theorem heightH_alpha {r : ℝ} (hr : 0 < r) :
    heightH (fun y : Rn n => alphaN n * |y 0|) 0 r = 1 := by
  set K := ∫ ω, (ω : Rn n) 0 ^ 2 ∂GMTFoundations.sphereMeasure n with hKdef
  have hα : alphaN n = 1 / √K := by
    rw [alphaN, GMTFoundations.sphereIntegral]
    simp [hKdef]
  have hpos : 0 < alphaN n := Singular.alphaN_pos
  have hK : 0 < K := by
    rw [hα] at hpos
    exact Real.sqrt_pos.1 (one_div_pos.1 hpos)
  have hpow : r ^ (n - 1) * r ^ 2 = r ^ (n + 1) := by
    rw [← pow_add]
    congr 1
    have := NeZero.ne n
    omega
  rw [heightH, GMTFoundations.sphereIntegral]
  simp only [zero_add, PiLp.smul_apply, smul_eq_mul, mul_pow, sq_abs]
  rw [integral_const_mul, integral_const_mul, ← hKdef, hα, div_pow, Real.sq_sqrt hK.le]
  have hr' : r ^ (n + 1) ≠ 0 := pow_ne_zero _ hr.ne'
  rw [← hpow] at hr' ⊢
  field_simp

/-- **Model solutions (non-vacuity check, not a theorem of the paper).** For every `n ≥ 1`:
`((y_1)⁺, χ_{(y_1)⁺ > 0})` is a variational solution on `ℝⁿ` with constant `1` and `0 ∉ Σ^H`
for it; `(|y_1|, χ_{|y_1| > 0})` is a variational solution on `ℝⁿ` with constant `1` and
`0 ∈ Σ^H` for it; and `H_0(α(n)|y_1|; r) = 1` for every `r > 0`. -/
theorem model_cases :
    (IsVariationalSolution univ 1 (halfPlaneSolution n) (posIndicator (halfPlaneSolution n)) ∧
      (0 : Rn n) ∉ sigmaH univ (halfPlaneSolution n) (posIndicator (halfPlaneSolution n))) ∧
    (IsVariationalSolution univ 1 (twoPlaneSolution n) (posIndicator (twoPlaneSolution n)) ∧
      (0 : Rn n) ∈ sigmaH univ (twoPlaneSolution n) (posIndicator (twoPlaneSolution n))) ∧
    ∀ r : ℝ, 0 < r → heightH (fun y : Rn n => alphaN n * |y 0|) 0 r = 1 :=
  ⟨⟨isVariationalSolution_halfPlane, zero_notMem_sigmaH_halfPlane⟩,
    ⟨isVariationalSolution_twoPlane, zero_mem_sigmaH_twoPlane⟩, fun _ hr => heightH_alpha hr⟩

end InnerVariational.Sanity
