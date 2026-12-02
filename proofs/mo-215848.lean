import OMAStatements.S_mo_215848

/-!
# Disproof of MathOverflow 215848 (Discrete minimal surface height vs. geometric median)

Source: https://mathoverflow.net/questions/215848

We refute `OMA.S_mo_215848.main` using the asymmetric rhombus with `n = 4` vertices
`v = [(1, 0), (0, 2), (-1, 0), (0, -2)]`, heights `u = [1, 0, 1, 0]`, and interior point
`x = (0, 0)`.

* By Cauchy–Schwarz with the balanced unit vectors `wᵢ = (q₀ - Vᵢ) / ‖q₀ - Vᵢ‖` summing to `0`,
  the unique geometric median of the four lifted vertices `(±1, 0, 1), (0, ±2, 0)` is
  `(0, 0, 2/3)`, directly above `x = (0, 0)`.
* Using `LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume` and
  `LinearMap.normDet_sq_eq_det_gram`, the area of the fan graph at height `h` is
  `4 * ENNReal.ofReal (√(5 h² - 8 h + 8)) * volume Δ₂`, which is minimized at `h = 4/5`.
* At `h = 4/5`, the sum of distances to the lifted vertices strictly exceeds that at `h = 2/3`,
  so `(0, 0, 4/5)` is not a geometric median.
-/

namespace OMA.P_mo_215848

open MeasureTheory OMA.S_mo_215848
open scoped ENNReal

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private noncomputable def vPoly : Fin 4 → E2
  | ⟨0, _⟩ => WithLp.toLp 2 ![1, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![0, 2]
  | ⟨2, _⟩ => WithLp.toLp 2 ![-1, 0]
  | ⟨3, _⟩ => WithLp.toLp 2 ![0, -2]

private def uHeight : Fin 4 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 0

private noncomputable def x0 : E2 := WithLp.toLp 2 ![0, 0]

private noncomputable def V (i : Fin 4) : E3 := lift (vPoly i) (uHeight i)

private lemma isConvexPolygon_vPoly : IsConvexPolygon 4 vPoly := by
  intro i j hji hjrot
  fin_cases i <;> fin_cases j <;>
    (simp [vPoly, orient, Fin.ext_iff] at hji hjrot ⊢; try norm_num)

private lemma x0_mem_interior : x0 ∈ interior (convexHull ℝ (Set.range vPoly)) := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hx0 : x0 = 0 := by ext k; fin_cases k <;> simp [x0]
  rw [hx0, sub_zero] at hy
  have hy0 : |y 0| < 1 / 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y 0).trans_lt hy
  have hy1 : |y 1| < 1 / 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y 1).trans_lt hy
  have h0l := (abs_lt.1 hy0).1
  have h0r := (abs_lt.1 hy0).2
  have h1l := (abs_lt.1 hy1).1
  have h1r := (abs_lt.1 hy1).2
  let w : Fin 4 → ℝ := ![1 / 4 + y 0 / 2, 1 / 4 + y 1 / 4, 1 / 4 - y 0 / 2, 1 / 4 - y 1 / 4]
  have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w i := by
    intro i _; fin_cases i <;> simp [w] <;> linarith
  have hw_sum : ∑ i : Fin 4, w i = 1 := by
    simp [Fin.sum_univ_four, w]; ring
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin 4)), vPoly i ∈ convexHull ℝ (Set.range vPoly) :=
    fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩
  have hcomb : ∑ i : Fin 4, w i • vPoly i = y := by
    ext k
    fin_cases k <;>
      simp [Fin.sum_univ_four, w, vPoly] <;> ring
  rw [← hcomb]
  exact (convex_convexHull ℝ (Set.range vPoly)).sum_mem hw_nn hw_sum hmem

private lemma not_coplanar_V : ¬ Coplanar ℝ (Set.range V) := by
  rw [coplanar_iff_finrank_le_two]
  have hmem : ∀ i j : Fin 4, V i - V j ∈ vectorSpan ℝ (Set.range V) := fun i j =>
    vsub_mem_vectorSpan ℝ ⟨i, rfl⟩ ⟨j, rfl⟩
  have htop : vectorSpan ℝ (Set.range V) = ⊤ := by
    rw [eq_top_iff]
    intro p _
    let e0 : E3 := (1 / 2 : ℝ) • (V 0 - V 2)
    let e1 : E3 := (1 / 4 : ℝ) • (V 1 - V 3)
    let e2 : E3 := (V 0 - V 1) - e0 + (2 : ℝ) • e1
    have he0 : e0 ∈ vectorSpan ℝ (Set.range V) := Submodule.smul_mem _ _ (hmem 0 2)
    have he1 : e1 ∈ vectorSpan ℝ (Set.range V) := Submodule.smul_mem _ _ (hmem 1 3)
    have he2 : e2 ∈ vectorSpan ℝ (Set.range V) :=
      Submodule.add_mem _ (Submodule.sub_mem _ (hmem 0 1) he0) (Submodule.smul_mem _ _ he1)
    have hp : p = p 0 • e0 + p 1 • e1 + p 2 • e2 := by
      ext k
      fin_cases k <;>
        simp [e0, e1, e2, V, lift, vPoly, uHeight] <;> ring
    rw [hp]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1))
      (Submodule.smul_mem _ _ he2)
  rw [htop, finrank_top, finrank_euclideanSpace_fin]
  omega

private lemma norm_sq_E3 (p : E3) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_E3 (p q : E3) : inner ℝ p q = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [mul_comm]

private lemma isGeometricMedian_two_thirds : IsGeometricMedian V (lift x0 (2 / 3)) := by
  intro q'
  let q0 : E3 := lift x0 (2 / 3)
  let s10 : ℝ := Real.sqrt 10
  have hs10_pos : 0 < s10 := Real.sqrt_pos.2 (by norm_num)
  have hs10_sq : s10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  let w : Fin 4 → E3 := fun i =>
    match i with
    | ⟨0, _⟩ => WithLp.toLp 2 ![-3 / s10, 0, -1 / s10]
    | ⟨1, _⟩ => WithLp.toLp 2 ![0, -3 / s10, 1 / s10]
    | ⟨2, _⟩ => WithLp.toLp 2 ![3 / s10, 0, -1 / s10]
    | ⟨3, _⟩ => WithLp.toLp 2 ![0, 3 / s10, 1 / s10]
  have hw_norm : ∀ i : Fin 4, ‖w i‖ = 1 := by
    intro i
    have hsq : ‖w i‖ ^ 2 = 1 := by
      rw [norm_sq_E3]
      fin_cases i <;> simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;> field_simp [ne_of_gt hs10_pos] <;> nlinarith [hs10_sq]
    nlinarith [norm_nonneg (w i)]
  have hw_sum : ∑ i : Fin 4, w i = 0 := by
    ext k
    fin_cases k <;> simp [Fin.sum_univ_four, w] <;> ring
  have hw_align : ∀ i : Fin 4, inner ℝ (w i) (q0 - V i) = dist q0 (V i) := by
    intro i
    rw [dist_eq_norm]
    have hnorm_sq : ‖q0 - V i‖ ^ 2 = (inner ℝ (w i) (q0 - V i)) ^ 2 := by
      rw [norm_sq_E3, inner_E3]
      fin_cases i <;>
        simp [q0, V, lift, x0, vPoly, uHeight, w] <;>
        field_simp [ne_of_gt hs10_pos] <;> nlinarith [hs10_sq]
    have hinner_nn : 0 ≤ inner ℝ (w i) (q0 - V i) := by
      rw [inner_E3]
      have hinv : 0 ≤ s10⁻¹ := inv_nonneg.2 (le_of_lt hs10_pos)
      fin_cases i <;>
        simp [q0, V, lift, x0, vPoly, uHeight, w, div_eq_mul_inv] <;> linarith
    nlinarith [norm_nonneg (q0 - V i)]
  have hcs : ∀ i : Fin 4, inner ℝ (w i) (q' - V i) ≤ dist q' (V i) := by
    intro i
    rw [dist_eq_norm]
    calc inner ℝ (w i) (q' - V i)
        ≤ |inner ℝ (w i) (q' - V i)| := le_abs_self _
      _ ≤ ‖w i‖ * ‖q' - V i‖ := abs_real_inner_le_norm _ _
      _ = ‖q' - V i‖ := by rw [hw_norm i, one_mul]
  have hsum_inner : ∑ i : Fin 4, inner ℝ (w i) (q' - V i) =
      ∑ i : Fin 4, inner ℝ (w i) (q0 - V i) := by
    have hdiff : ∀ i : Fin 4,
        inner ℝ (w i) (q' - V i) - inner ℝ (w i) (q0 - V i) = inner ℝ (w i) (q' - q0) := by
      intro i
      rw [← inner_sub_right]
      congr 1; abel
    have hsub : (∑ i : Fin 4, inner ℝ (w i) (q' - V i)) -
        (∑ i : Fin 4, inner ℝ (w i) (q0 - V i)) = 0 := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [hdiff]
      rw [← sum_inner, hw_sum, inner_zero_left]
    linarith
  calc ∑ i : Fin 4, dist q0 (V i)
      = ∑ i : Fin 4, inner ℝ (w i) (q0 - V i) := by
        refine Finset.sum_congr rfl fun i _ => (hw_align i).symm
    _ = ∑ i : Fin 4, inner ℝ (w i) (q' - V i) := hsum_inner.symm
    _ ≤ ∑ i : Fin 4, dist q' (V i) := Finset.sum_le_sum fun i _ => hcs i

/-- Standard 2-simplex in `E2`. -/
private def Δ2 : Set E2 := {z | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ 1}

/-- Open interior of the standard 2-simplex in `E2`. -/
private def Δ2o : Set E2 := {z | 0 < z 0 ∧ 0 < z 1 ∧ z 0 + z 1 < 1}

private lemma volume_Δ2o_eq : volume Δ2o = volume Δ2 := by
  refine le_antisymm (measure_mono fun z hz => ⟨le_of_lt hz.1, le_of_lt hz.2.1, le_of_lt hz.2.2⟩) ?_
  let L0 : Submodule ℝ E2 := LinearMap.ker (EuclideanSpace.proj (0 : Fin 2)).toLinearMap
  let L1 : Submodule ℝ E2 := LinearMap.ker (EuclideanSpace.proj (1 : Fin 2)).toLinearMap
  let L2 : Submodule ℝ E2 :=
    LinearMap.ker ((EuclideanSpace.proj (0 : Fin 2)).toLinearMap +
      (EuclideanSpace.proj (1 : Fin 2)).toLinearMap)
  let e0 : E2 := WithLp.toLp 2 ![1, 0]
  have hL0_ne : L0 ≠ ⊤ := by
    intro htop
    have : e0 ∈ L0 := htop ▸ Submodule.mem_top
    simp [L0, e0] at this
  have hL1_ne : L1 ≠ ⊤ := by
    intro htop
    have : WithLp.toLp 2 ![0, 1] ∈ L1 := htop ▸ Submodule.mem_top
    simp [L1] at this
  have hL2_ne : L2 ≠ ⊤ := by
    intro htop
    have : e0 ∈ L2 := htop ▸ Submodule.mem_top
    simp [L2, e0] at this
  have hvol0 : volume (L0 : Set E2) = 0 := Measure.addHaar_submodule volume L0 hL0_ne
  have hvol1 : volume (L1 : Set E2) = 0 := Measure.addHaar_submodule volume L1 hL1_ne
  have hvol2 : volume ((fun z : E2 => e0 + z) '' (L2 : Set E2)) = 0 := by
    have heq : (fun z : E2 => e0 + z) '' (L2 : Set E2) = (fun z : E2 => (-e0) + z) ⁻¹' (L2 : Set E2) := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩; simpa using hz
      · intro hy; exact ⟨(-e0) + y, hy, by simp⟩
    rw [heq, measure_preimage_add]
    exact Measure.addHaar_submodule volume L2 hL2_ne
  have hsub : Δ2 ⊆ Δ2o ∪ ((L0 : Set E2) ∪ ((L1 : Set E2) ∪ (fun z : E2 => e0 + z) '' (L2 : Set E2))) := by
    intro z hz
    by_cases h0 : z 0 = 0
    · right; left; simpa [L0] using h0
    · by_cases h1 : z 1 = 0
      · right; right; left; simpa [L1] using h1
      · by_cases h2 : z 0 + z 1 = 1
        · right; right; right
          refine ⟨z - e0, ?_, by abel⟩
          change (z - e0) 0 + (z - e0) 1 = 0
          simp only [PiLp.sub_apply, e0, Matrix.cons_val_zero, Matrix.cons_val_one]
          linarith
        · left
          exact ⟨lt_of_le_of_ne hz.1 (Ne.symm h0), lt_of_le_of_ne hz.2.1 (Ne.symm h1),
            lt_of_le_of_ne hz.2.2 h2⟩
  calc volume Δ2
      ≤ volume (Δ2o ∪ ((L0 : Set E2) ∪ ((L1 : Set E2) ∪ (fun z : E2 => e0 + z) '' (L2 : Set E2)))) :=
        measure_mono hsub
    _ ≤ volume Δ2o + volume ((L0 : Set E2) ∪ ((L1 : Set E2) ∪ (fun z : E2 => e0 + z) '' (L2 : Set E2))) :=
        measure_union_le _ _
    _ ≤ volume Δ2o + (volume (L0 : Set E2) + volume ((L1 : Set E2) ∪ (fun z : E2 => e0 + z) '' (L2 : Set E2))) := by
        gcongr; exact measure_union_le _ _
    _ ≤ volume Δ2o + (volume (L0 : Set E2) + (volume (L1 : Set E2) +
          volume ((fun z : E2 => e0 + z) '' (L2 : Set E2)))) := by
        gcongr; exact measure_union_le _ _
    _ = volume Δ2o := by rw [hvol0, hvol1, hvol2]; simp

/-- Linear map sending `z ∈ E2` to `z 0 • (q - p) + z 1 • (r - p)`. -/
private noncomputable def triLin (p q r : E3) : E2 →ₗ[ℝ] E3 :=
  { toFun := fun z => z 0 • (q - p) + z 1 • (r - p)
    map_add' := fun a b => by
      simp only [PiLp.add_apply, add_smul]; abel
    map_smul' := fun c a => by
      simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }

private lemma convexHull_triple_eq (p q r : E3) :
    convexHull ℝ ({p, q, r} : Set E3) = (fun w => p + w) '' (triLin p q r '' Δ2) := by
  apply Set.Subset.antisymm
  · have hconv_Δ2 : Convex ℝ Δ2 := by
      intro x hx y hy a b ha hb hab
      exact ⟨by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith [hx.1, hy.1],
        by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith [hx.2.1, hy.2.1],
        by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith [hx.2.2, hy.2.2]⟩
    have hconv : Convex ℝ ((fun w => p + w) '' (triLin p q r '' Δ2)) := by
      have h1 : Convex ℝ (triLin p q r '' Δ2) := hconv_Δ2.linear_image (triLin p q r)
      simpa [add_comm] using h1.translate p
    refine convexHull_min ?_ hconv
    intro y hy
    rcases hy with hy | hy | hy
    · rw [hy]
      refine ⟨0, ⟨WithLp.toLp 2 ![0, 0], ⟨by simp, by simp, by simp⟩, by simp [triLin]⟩, by simp⟩
    · rw [hy]
      refine ⟨q - p, ⟨WithLp.toLp 2 ![1, 0], ⟨by simp, by simp, by simp⟩, by simp [triLin]⟩, by abel⟩
    · rw [hy]
      refine ⟨r - p, ⟨WithLp.toLp 2 ![0, 1], ⟨by simp, by simp, by simp⟩, by simp [triLin]⟩, by abel⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    dsimp only
    have hcomb : p + triLin p q r z = (1 - z 0 - z 1) • p + z 0 • q + z 1 • r := by
      simp only [triLin, LinearMap.coe_mk, AddHom.coe_mk]
      module
    rw [hcomb]
    let w : Fin 3 → ℝ := ![1 - z 0 - z 1, z 0, z 1]
    let pts : Fin 3 → E3 := ![p, q, r]
    have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
      intro i _; fin_cases i <;> simp [w] <;> linarith [hz.1, hz.2.1, hz.2.2]
    have hw_sum : ∑ i : Fin 3, w i = 1 := by
      simp [Fin.sum_univ_three, w]; ring
    have hmem : ∀ i ∈ (Finset.univ : Finset (Fin 3)), pts i ∈ convexHull ℝ ({p, q, r} : Set E3) := by
      intro i _; fin_cases i <;> exact subset_convexHull ℝ _ (by simp [pts])
    have heq : ∑ i : Fin 3, w i • pts i = (1 - z 0 - z 1) • p + z 0 • q + z 1 • r := by
      simp [Fin.sum_univ_three, w, pts]
    rw [← heq]
    exact (convex_convexHull ℝ _).sum_mem hw_nn hw_sum hmem

private lemma normDet_triLin (i : Fin 4) (h : ℝ) :
    (triLin (lift x0 h) (V i) (V (finRotate 4 i))).normDet =
      Real.sqrt (5 * h ^ 2 - 8 * h + 8) := by
  let f := triLin (lift x0 h) (V i) (V (finRotate 4 i))
  have hsq : f.normDet ^ 2 = 5 * h ^ 2 - 8 * h + 8 := by
    have hg := f.normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin 2) ℝ)
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hg
    rw [hg, Matrix.det_fin_two]
    simp only [Matrix.gram_apply, EuclideanSpace.basisFun_apply]
    have hf0 : f (EuclideanSpace.single (0 : Fin 2) 1) = V i - lift x0 h := by
      simp [f, triLin]
    have hf1 : f (EuclideanSpace.single (1 : Fin 2) 1) = V (finRotate 4 i) - lift x0 h := by
      simp [f, triLin]
    rw [hf0, hf1]
    simp only [inner_E3]
    fin_cases i <;>
      simp [V, lift, x0, vPoly, uHeight] <;> ring
  have hnn : 0 ≤ 5 * h ^ 2 - 8 * h + 8 := by nlinarith [sq_nonneg (h - 4 / 5)]
  have hnd_nn : 0 ≤ f.normDet := f.normDet_nonneg
  have hsq_eq : f.normDet ^ 2 = (Real.sqrt (5 * h ^ 2 - 8 * h + 8)) ^ 2 := by
    rw [hsq, Real.sq_sqrt hnn]
  nlinarith [Real.sqrt_nonneg (5 * h ^ 2 - 8 * h + 8)]

private lemma euclidHausdorff_image_add_left (a : E3) (s : Set E3) :
    μHE[2] ((fun w : E3 => a + w) '' s) = μHE[2] s := by
  have heq : (fun w : E3 => a + w) '' s = (fun w : E3 => (-a) + w) ⁻¹' s := by
    ext y; constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro hy; exact ⟨(-a) + y, hy, by simp⟩
  rw [heq]
  exact measure_preimage_add μHE[2] (-a) s

private lemma fanArea_formula (h : ℝ) :
    fanArea 4 vPoly uHeight x0 h =
      4 * (ENNReal.ofReal (Real.sqrt (5 * h ^ 2 - 8 * h + 8)) * volume Δ2) := by
  let T : Fin 4 → Set E3 := fun i =>
    convexHull ℝ {lift x0 h, V i, V (finRotate 4 i)}
  let To : Fin 4 → Set E3 := fun i =>
    (fun w => lift x0 h + w) '' (triLin (lift x0 h) (V i) (V (finRotate 4 i)) '' Δ2o)
  have hT_vol : ∀ i : Fin 4,
      μHE[2] (T i) = ENNReal.ofReal (Real.sqrt (5 * h ^ 2 - 8 * h + 8)) * volume Δ2 := by
    intro i
    change μHE[2] (convexHull ℝ {lift x0 h, V i, V (finRotate 4 i)}) = _
    rw [convexHull_triple_eq, euclidHausdorff_image_add_left]
    have hfr : Module.finrank ℝ E2 = 2 := finrank_euclideanSpace_fin
    have himg := (triLin (lift x0 h) (V i) (V (finRotate 4 i))).euclideanHausdorffMeasure_image_eq_normDet_mul_volume Δ2
    rw [hfr, normDet_triLin] at himg
    exact himg
  have hTo_vol : ∀ i : Fin 4,
      μHE[2] (To i) = ENNReal.ofReal (Real.sqrt (5 * h ^ 2 - 8 * h + 8)) * volume Δ2 := by
    intro i
    rw [euclidHausdorff_image_add_left]
    have hfr : Module.finrank ℝ E2 = 2 := finrank_euclideanSpace_fin
    have himg := (triLin (lift x0 h) (V i) (V (finRotate 4 i))).euclideanHausdorffMeasure_image_eq_normDet_mul_volume Δ2o
    rw [hfr, normDet_triLin, volume_Δ2o_eq] at himg
    exact himg
  have hupper : fanArea 4 vPoly uHeight x0 h ≤
      4 * (ENNReal.ofReal (Real.sqrt (5 * h ^ 2 - 8 * h + 8)) * volume Δ2) := by
    calc fanArea 4 vPoly uHeight x0 h
        = μHE[2] (⋃ i : Fin 4, T i) := rfl
      _ ≤ ∑ i : Fin 4, μHE[2] (T i) := measure_iUnion_fintype_le _ _
      _ = ∑ _i : Fin 4, (ENNReal.ofReal (Real.sqrt (5 * h ^ 2 - 8 * h + 8)) * volume Δ2) :=
          Finset.sum_congr rfl fun i _ => hT_vol i
      _ = 4 * (ENNReal.ofReal (Real.sqrt (5 * h ^ 2 - 8 * h + 8)) * volume Δ2) := by
          simp
  -- Lower bound using the 4 pairwise disjoint open quadrants Q i
  let Q : Fin 4 → Set E3 := fun i =>
    match i with
    | ⟨0, _⟩ => {p | 0 < p 0 ∧ 0 < p 1}
    | ⟨1, _⟩ => {p | p 0 < 0 ∧ 0 < p 1}
    | ⟨2, _⟩ => {p | p 0 < 0 ∧ p 1 < 0}
    | ⟨3, _⟩ => {p | 0 < p 0 ∧ p 1 < 0}
  have hQ_meas : ∀ i ∈ (Finset.univ : Finset (Fin 4)), MeasurableSet (Q i) := by
    intro i _
    have hc0 : Continuous (fun p : E3 => p 0) := EuclideanSpace.proj (0 : Fin 3) |>.continuous
    have hc1 : Continuous (fun p : E3 => p 1) := EuclideanSpace.proj (1 : Fin 3) |>.continuous
    fin_cases i
    · exact ((isOpen_lt continuous_const hc0).inter (isOpen_lt continuous_const hc1)).measurableSet
    · exact ((isOpen_lt hc0 continuous_const).inter (isOpen_lt continuous_const hc1)).measurableSet
    · exact ((isOpen_lt hc0 continuous_const).inter (isOpen_lt hc1 continuous_const)).measurableSet
    · exact ((isOpen_lt continuous_const hc0).inter (isOpen_lt hc1 continuous_const)).measurableSet
  have hQ_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 4)) Q := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro p hpi hpj
    fin_cases i <;> fin_cases j <;> simp only [Q, Set.mem_ofPred_eq] at hpi hpj <;>
      first | exact hij rfl | linarith
  have hTo_sub : ∀ i : Fin 4, To i ⊆ Q i ∩ fanGraph 4 vPoly uHeight x0 h := by
    intro i p hp
    rcases hp with ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · fin_cases i <;>
        simp [Q, triLin, V, lift, x0, vPoly, uHeight] <;>
        constructor <;> linarith [hz.1, hz.2.1]
    · refine Set.mem_iUnion.2 ⟨i, ?_⟩
      change lift x0 h + triLin (lift x0 h) (V i) (V (finRotate 4 i)) z ∈
        convexHull ℝ {lift x0 h, V i, V (finRotate 4 i)}
      rw [convexHull_triple_eq]
      exact ⟨_, ⟨z, ⟨le_of_lt hz.1, le_of_lt hz.2.1, le_of_lt hz.2.2⟩, rfl⟩, rfl⟩
  let μ : Measure E3 := (μHE[2] : Measure E3).restrict (fanGraph 4 vPoly uHeight x0 h)
  have hlower : 4 * (ENNReal.ofReal (Real.sqrt (5 * h ^ 2 - 8 * h + 8)) * volume Δ2) ≤
      fanArea 4 vPoly uHeight x0 h := by
    calc 4 * (ENNReal.ofReal (Real.sqrt (5 * h ^ 2 - 8 * h + 8)) * volume Δ2)
        = ∑ _i : Fin 4, (ENNReal.ofReal (Real.sqrt (5 * h ^ 2 - 8 * h + 8)) * volume Δ2) := by
          simp
      _ = ∑ i : Fin 4, μHE[2] (To i) := Finset.sum_congr rfl fun i _ => (hTo_vol i).symm
      _ ≤ ∑ i : Fin 4, μ (Q i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Measure.restrict_apply (hQ_meas i (Finset.mem_univ i))]
          exact measure_mono (hTo_sub i)
      _ = μ (⋃ i ∈ (Finset.univ : Finset (Fin 4)), Q i) :=
          (measure_biUnion_finset hQ_disj hQ_meas).symm
      _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = fanArea 4 vPoly uHeight x0 h := by
          rw [Measure.restrict_apply_univ]; rfl
  exact le_antisymm hupper hlower

private lemma fanArea_min_four_fifths :
    ∀ h' : ℝ, fanArea 4 vPoly uHeight x0 (4 / 5) ≤ fanArea 4 vPoly uHeight x0 h' := by
  intro h'
  rw [fanArea_formula, fanArea_formula]
  have hle : 5 * (4 / 5 : ℝ) ^ 2 - 8 * (4 / 5) + 8 ≤ 5 * h' ^ 2 - 8 * h' + 8 := by
    nlinarith [sq_nonneg (h' - 4 / 5)]
  have hsq : Real.sqrt (5 * (4 / 5 : ℝ) ^ 2 - 8 * (4 / 5) + 8) ≤
      Real.sqrt (5 * h' ^ 2 - 8 * h' + 8) := Real.sqrt_le_sqrt hle
  gcongr

private lemma not_isGeometricMedian_four_fifths :
    ¬ IsGeometricMedian V (lift x0 (4 / 5)) := by
  intro hmed
  have hle := hmed (lift x0 (2 / 3))
  have hdist : ∀ (p q : E3) (a : ℝ), 0 ≤ a → ‖p - q‖ ^ 2 = a → dist p q = Real.sqrt a := by
    intro p q a ha hsq
    rw [dist_eq_norm]
    have := Real.sq_sqrt ha
    nlinarith [norm_nonneg (p - q), Real.sqrt_nonneg a]
  have h40 : dist (lift x0 (4 / 5)) (V 0) = Real.sqrt (26 / 25) :=
    hdist _ _ _ (by norm_num) (by rw [norm_sq_E3]; simp [V, lift, x0, vPoly, uHeight]; norm_num)
  have h41 : dist (lift x0 (4 / 5)) (V 1) = Real.sqrt (116 / 25) :=
    hdist _ _ _ (by norm_num) (by rw [norm_sq_E3]; simp [V, lift, x0, vPoly, uHeight]; norm_num)
  have h42 : dist (lift x0 (4 / 5)) (V 2) = Real.sqrt (26 / 25) :=
    hdist _ _ _ (by norm_num) (by rw [norm_sq_E3]; simp [V, lift, x0, vPoly, uHeight]; norm_num)
  have h43 : dist (lift x0 (4 / 5)) (V 3) = Real.sqrt (116 / 25) :=
    hdist _ _ _ (by norm_num) (by rw [norm_sq_E3]; simp [V, lift, x0, vPoly, uHeight]; norm_num)
  have h20 : dist (lift x0 (2 / 3)) (V 0) = Real.sqrt (10 / 9) :=
    hdist _ _ _ (by norm_num) (by rw [norm_sq_E3]; simp [V, lift, x0, vPoly, uHeight]; norm_num)
  have h21 : dist (lift x0 (2 / 3)) (V 1) = Real.sqrt (40 / 9) :=
    hdist _ _ _ (by norm_num) (by rw [norm_sq_E3]; simp [V, lift, x0, vPoly, uHeight]; norm_num)
  have h22 : dist (lift x0 (2 / 3)) (V 2) = Real.sqrt (10 / 9) :=
    hdist _ _ _ (by norm_num) (by rw [norm_sq_E3]; simp [V, lift, x0, vPoly, uHeight]; norm_num)
  have h23 : dist (lift x0 (2 / 3)) (V 3) = Real.sqrt (40 / 9) :=
    hdist _ _ _ (by norm_num) (by rw [norm_sq_E3]; simp [V, lift, x0, vPoly, uHeight]; norm_num)
  simp only [Fin.sum_univ_four, h40, h41, h42, h43, h20, h21, h22, h23] at hle
  -- Show 2*√(26/25) + 2*√(116/25) > 2*√(10/9) + 2*√(40/9)
  have ha : Real.sqrt (26 / 25) = Real.sqrt 26 / 5 := by
    rw [Real.sqrt_div (by norm_num), show Real.sqrt 25 = 5 by norm_num]
  have hb : Real.sqrt (116 / 25) = 2 * Real.sqrt 29 / 5 := by
    rw [Real.sqrt_div (by norm_num), show (116 : ℝ) = 4 * 29 by norm_num,
      Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num,
      show Real.sqrt 25 = 5 by norm_num]
  have hc : Real.sqrt (10 / 9) = Real.sqrt 10 / 3 := by
    rw [Real.sqrt_div (by norm_num), show Real.sqrt 9 = 3 by norm_num]
  have hd : Real.sqrt (40 / 9) = 2 * Real.sqrt 10 / 3 := by
    rw [Real.sqrt_div (by norm_num), show (40 : ℝ) = 4 * 10 by norm_num,
      Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num,
      show Real.sqrt 9 = 3 by norm_num]
  rw [ha, hb, hc, hd] at hle
  have hsimp : Real.sqrt 26 + 2 * Real.sqrt 29 ≤ 5 * Real.sqrt 10 := by linarith
  have hs26 : Real.sqrt 26 ^ 2 = 26 := Real.sq_sqrt (by norm_num)
  have hs29 : Real.sqrt 29 ^ 2 = 29 := Real.sq_sqrt (by norm_num)
  have hs10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have h1 : (Real.sqrt 26 + 2 * Real.sqrt 29) ^ 2 ≤ (5 * Real.sqrt 10) ^ 2 := by
    nlinarith [Real.sqrt_nonneg 26, Real.sqrt_nonneg 29, Real.sqrt_nonneg 10]
  have h2 : 4 * (Real.sqrt 26 * Real.sqrt 29) ≤ 108 := by nlinarith
  have h3 : (4 * (Real.sqrt 26 * Real.sqrt 29)) ^ 2 ≤ 108 ^ 2 := by
    have hnn : 0 ≤ 4 * (Real.sqrt 26 * Real.sqrt 29) := by positivity
    nlinarith
  have h4 : (4 * (Real.sqrt 26 * Real.sqrt 29)) ^ 2 = 16 * (26 * 29) := by
    rw [mul_pow, mul_pow, hs26, hs29]; ring
  linarith

end OMA.P_mo_215848

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215848.main) := by
  intro hmain
  have h := hmain 4 OMA.P_mo_215848.vPoly OMA.P_mo_215848.uHeight OMA.P_mo_215848.x0
    (by decide)
    OMA.P_mo_215848.isConvexPolygon_vPoly
    OMA.P_mo_215848.x0_mem_interior
    OMA.P_mo_215848.not_coplanar_V
    ⟨2 / 3, OMA.P_mo_215848.isGeometricMedian_two_thirds⟩
    (4 / 5)
    OMA.P_mo_215848.fanArea_min_four_fifths
  exact OMA.P_mo_215848.not_isGeometricMedian_four_fifths h
