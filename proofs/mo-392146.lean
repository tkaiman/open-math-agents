import OMAStatements.S_mo_392146
import Mathlib

/-!
# Proof of MathOverflow 392146 (A bounded search for a singular binary row choice)

Source: https://mathoverflow.net/questions/392146

For a prime `p`, `m = n + 1`, and any set `S` of `p` distinct binary assignments `Fin m → Bool`,
we prove `success S ≥ 1 / 3` via the second-moment (Paley–Zygmund) inequality:

1. Each `selected D x` is uniformly distributed over `M_m(𝔽_p)`, so the probability `q_m` that it
   is singular equals `1 - ∏_{i < m} (1 - p^i / p^m) ≥ 1 / p`.
2. For distinct `x ≠ y` agreeing on `r ≤ m - 1` rows, conditioning on the `r` shared rows gives
   the exact pair probability
   `ℙ(E_x ∩ E_y) = q_m^2 + (1 - q_m) F(r, m - r) (1 - F(0, r))`,
   where `F(r, m - r) ≤ 1 - 1 / p` and `1 - F(0, r) ≤ 1 / (p (p - 1))`, so
   `ℙ(E_x ∩ E_y) ≤ q_m^2 + 1 / p^2`.
3. Setting `u = p * q_m ≥ 1`, we obtain `𝔼[N^2] ≤ u + u^2 + 1 ≤ 3 u^2`, and Cauchy–Schwarz
   yields `success S ≥ (𝔼[N])^2 / 𝔼[N^2] ≥ 1 / 3`.
-/

namespace OMA.P_mo_392146

open scoped BigOperators Classical
open OMA.S_mo_392146

/-- Elementary union bound: `1 - ∏_{i ∈ s} (1 - a i) ≤ ∑_{i ∈ s} a i` for `a i ∈ [0, 1]`. -/
private lemma one_sub_prod_le_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∏ i ∈ s, (1 - a i) ≤ ∑ i ∈ s, a i := by
  induction s using Finset.induction with
  | empty => simp
  | @insert x t hxt ih =>
    have hxt0 : ∀ i ∈ t, 0 ≤ a i := fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
    have hxt1 : ∀ i ∈ t, a i ≤ 1 := fun i hi => ha1 i (Finset.mem_insert_of_mem hi)
    have hih := ih hxt0 hxt1
    have hax0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x t)
    have hax1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x t)
    have hprod_le : ∏ i ∈ t, (1 - a i) ≤ 1 :=
      Finset.prod_le_one (fun i hi => by linarith [hxt1 i hi]) (fun i hi => by linarith [hxt0 i hi])
    rw [Finset.prod_insert hxt, Finset.sum_insert hxt]
    nlinarith

/-- Count of `k`-tuples in `Fin m → ZMod p` that are linearly independent and whose span is
disjoint from a fixed `d`-dimensional subspace `W`. -/
private lemma card_extend_indep {p m : ℕ} [Fact p.Prime] (k : ℕ)
    (W : Submodule (ZMod p) (Fin m → ZMod p)) :
    (Finset.univ.filter fun u : Fin k → (Fin m → ZMod p) =>
      LinearIndependent (ZMod p) u ∧
        Disjoint (Submodule.span (ZMod p) (Set.range u)) W).card =
    ∏ i ∈ Finset.range k, (p ^ m - p ^ (Module.finrank (ZMod p) W + i)) := by
  induction k with
  | zero =>
    rw [Finset.range_zero, Finset.prod_empty]
    have hfilt : (Finset.univ.filter fun u : Fin 0 → (Fin m → ZMod p) =>
        LinearIndependent (ZMod p) u ∧
          Disjoint (Submodule.span (ZMod p) (Set.range u)) W) = Finset.univ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      refine ⟨linearIndependent_empty_type, ?_⟩
      have hr : Set.range u = ∅ := Set.range_eq_empty u
      rw [hr, Submodule.span_empty]
      exact disjoint_bot_left
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
  | succ k ih =>
    let V := Fin m → ZMod p
    let goodK : Finset (Fin k → V) := Finset.univ.filter fun u =>
      LinearIndependent (ZMod p) u ∧ Disjoint (Submodule.span (ZMod p) (Set.range u)) W
    let goodSucc : Finset (Fin (k + 1) → V) := Finset.univ.filter fun u =>
      LinearIndependent (ZMod p) u ∧ Disjoint (Submodule.span (ZMod p) (Set.range u)) W
    let fiber : (Fin k → V) → Finset V := fun u =>
      Finset.univ.filter fun v => v ∉ Submodule.span (ZMod p) (Set.range u) ⊔ W
    -- Bijection between goodSucc and Σ u ∈ goodK, fiber u
    have hbij : goodSucc.card = ∑ u ∈ goodK, (fiber u).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun u _ => (⟨fun i : Fin k => u i.castSucc, u (Fin.last k)⟩ : Σ _ : Fin k → V, V))
        ?_ ?_ ?_
      · intro u hu
        rcases (Finset.mem_filter.1 hu).2 with ⟨hli, hdisj⟩
        have hli_init : LinearIndependent (ZMod p) (fun i : Fin k => u i.castSucc) :=
          hli.comp Fin.castSucc (Fin.castSucc_injective k)
        have hsub_range : Set.range (fun i : Fin k => u i.castSucc) ⊆ Set.range u := by
          rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩
        have hdisj_init : Disjoint (Submodule.span (ZMod p) (Set.range (fun i : Fin k => u i.castSucc))) W :=
          hdisj.mono_left (Submodule.span_mono hsub_range)
        have hv_not : u (Fin.last k) ∉ Submodule.span (ZMod p) (Set.range (fun i : Fin k => u i.castSucc)) ⊔ W := by
          intro hmem
          rcases Submodule.mem_sup.1 hmem with ⟨s, hs, w, hw, hsw⟩
          have hw_in_span : w ∈ Submodule.span (ZMod p) (Set.range u) := by
            have h1 : u (Fin.last k) ∈ Submodule.span (ZMod p) (Set.range u) :=
              Submodule.subset_span ⟨Fin.last k, rfl⟩
            have h2 : s ∈ Submodule.span (ZMod p) (Set.range u) :=
              Submodule.span_mono hsub_range hs
            have : w = u (Fin.last k) - s := by rw [← hsw]; abel
            rw [this]
            exact Submodule.sub_mem _ h1 h2
          have hw0 : w = 0 := by
            have hbot := (disjoint_iff.1 hdisj)
            have hmem_inf : w ∈ Submodule.span (ZMod p) (Set.range u) ⊓ W := ⟨hw_in_span, hw⟩
            rw [hbot, Submodule.mem_bot] at hmem_inf
            exact hmem_inf
          rw [hw0, add_zero] at hsw
          have hmem_s : u (Fin.last k) ∈ Submodule.span (ZMod p) (Set.range (fun i : Fin k => u i.castSucc)) := by
            rwa [← hsw]
          have hnot_s : u (Fin.last k) ∉ Submodule.span (ZMod p) (u '' {j : Fin (k + 1) | j ≠ Fin.last k}) :=
            hli.notMem_span_image (by simp)
          apply hnot_s
          refine Submodule.span_mono ?_ hmem_s
          rintro _ ⟨i, rfl⟩
          exact ⟨i.castSucc, Fin.castSucc_ne_last i, rfl⟩
        exact Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hli_init, hdisj_init⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hv_not⟩⟩
      · intro u₁ _ u₂ _ heq
        have h1 : (fun i : Fin k => u₁ i.castSucc) = (fun i : Fin k => u₂ i.castSucc) :=
          congrArg Sigma.fst heq
        have h2 : u₁ (Fin.last k) = u₂ (Fin.last k) := by
          simpa using congrArg Sigma.snd heq
        ext j
        refine Fin.lastCases ?_ ?_ j
        · exact congrFun h2 _
        · intro i; exact congrFun (congrFun h1 i) _
      · rintro ⟨u₀, v⟩ huv
        rcases Finset.mem_sigma.1 huv with ⟨hu₀, hv⟩
        rcases (Finset.mem_filter.1 hu₀).2 with ⟨hli₀, hdisj₀⟩
        have hv_not : v ∉ Submodule.span (ZMod p) (Set.range u₀) ⊔ W := (Finset.mem_filter.1 hv).2
        let u : Fin (k + 1) → V := Fin.snoc u₀ v
        have hrange_u : Set.range u = insert v (Set.range u₀) := by
          ext x
          constructor
          · rintro ⟨j, rfl⟩
            refine Fin.lastCases ?_ ?_ j
            · simp [u]
            · intro i; right; exact ⟨i, by simp [u]⟩
          · rintro (rfl | ⟨i, rfl⟩)
            · exact ⟨Fin.last k, by simp [u]⟩
            · exact ⟨i.castSucc, by simp [u]⟩
        have hspan_u : Submodule.span (ZMod p) (Set.range u) =
            Submodule.span (ZMod p) {v} ⊔ Submodule.span (ZMod p) (Set.range u₀) := by
          rw [hrange_u, Set.insert_eq, Submodule.span_union]
        have hli_u : LinearIndependent (ZMod p) u := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          rw [Fin.sum_univ_castSucc] at hg
          have hu_cs : ∀ i : Fin k, u i.castSucc = u₀ i := fun i => by simp [u]
          have hu_last : u (Fin.last k) = v := by simp [u]
          simp only [hu_cs, hu_last] at hg
          have hg_last : g (Fin.last k) = 0 := by
            by_contra hne
            have hv_mem : v ∈ Submodule.span (ZMod p) (Set.range u₀) := by
              have h1 : v = -(g (Fin.last k))⁻¹ • (∑ i : Fin k, g i.castSucc • u₀ i) := by
                have h2 : g (Fin.last k) • v = -(∑ i : Fin k, g i.castSucc • u₀ i) :=
                  eq_neg_of_add_eq_zero_right hg
                rw [neg_smul, ← smul_neg, ← h2, inv_smul_smul₀ hne]
              rw [h1]
              refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
              exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
            exact hv_not (Submodule.mem_sup_left hv_mem)
          rw [hg_last, zero_smul, add_zero] at hg
          have hg_init := Fintype.linearIndependent_iff.1 hli₀ (fun i => g i.castSucc) hg
          intro j
          refine Fin.lastCases hg_last (fun i => hg_init i) j
        have hdisj_u : Disjoint (Submodule.span (ZMod p) (Set.range u)) W := by
          rw [Submodule.disjoint_def]
          intro x hxS hxW
          rw [hspan_u] at hxS
          rcases Submodule.mem_sup.1 hxS with ⟨y, hy, s, hs, rfl⟩
          rcases Submodule.mem_span_singleton.1 hy with ⟨a, rfl⟩
          have ha0 : a = 0 := by
            by_contra ha
            have hv_in : v ∈ Submodule.span (ZMod p) (Set.range u₀) ⊔ W := by
              have h1 : v = a⁻¹ • ((a • v + s) - s) := by
                rw [add_sub_cancel_right, inv_smul_smul₀ ha]
              rw [h1]
              refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
              · exact Submodule.mem_sup_right hxW
              · exact Submodule.mem_sup_left hs
            exact hv_not hv_in
          rw [ha0, zero_smul, zero_add] at hxW ⊢
          exact Submodule.disjoint_def.1 hdisj₀ s hs hxW
        refine ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hli_u, hdisj_u⟩, ?_⟩
        refine Sigma.ext ?_ (heq_of_eq ?_)
        · ext i j; simp [u]
        · simp [u]
    -- Compute each fiber size = p^m - p^(finrank W + k)
    have hfiber_card : ∀ u ∈ goodK,
        (fiber u).card = p ^ m - p ^ (Module.finrank (ZMod p) W + k) := by
      intro u hu
      rcases (Finset.mem_filter.1 hu).2 with ⟨hli, hdisj⟩
      let S : Submodule (ZMod p) V := Submodule.span (ZMod p) (Set.range u) ⊔ W
      have hfin_span : Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range u)) = k := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hfin_S : Module.finrank (ZMod p) S = Module.finrank (ZMod p) W + k := by
        have hdim := Submodule.finrank_sup_add_finrank_inf_eq
          (Submodule.span (ZMod p) (Set.range u)) W
        have hinf : Submodule.span (ZMod p) (Set.range u) ⊓ W = ⊥ := disjoint_iff.1 hdisj
        rw [hinf, finrank_bot, add_zero, hfin_span, add_comm] at hdim
        exact hdim
      have hcard_S : (Finset.univ.filter fun v : V => v ∈ S).card =
          p ^ (Module.finrank (ZMod p) W + k) := by
        have h1 : (Finset.univ.filter fun v : V => v ∈ S).card = Fintype.card S := by
          rw [Fintype.card_subtype]
        rw [h1, Module.card_eq_pow_finrank (K := ZMod p) (V := S), ZMod.card, hfin_S]
      have hcard_V : (Finset.univ : Finset V).card = p ^ m := by
        simp [V, ZMod.card]
      have hcompl : (fiber u).card + (Finset.univ.filter fun v : V => v ∈ S).card =
          (Finset.univ : Finset V).card := by
        simpa [fiber, S, add_comm] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (p := fun v => v ∈ S)
      omega
    rw [hbij, Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul,
      Finset.prod_range_succ, ih]

/-- Equivalence between `M.det ≠ 0` and linear independence of rows over a field. -/
private lemma det_ne_zero_iff_row_li {p m : ℕ} [Fact p.Prime]
    (M : Matrix (Fin m) (Fin m) (ZMod p)) :
    M.det ≠ 0 ↔ LinearIndependent (ZMod p) (fun i : Fin m => M i) := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  rfl

/-- Product factor `F p m a b = ∏_{i < b} (1 - p^(a + i) / p^m)`. -/
private noncomputable def F (p m a b : ℕ) : ℝ :=
  ∏ i ∈ Finset.range b, (1 - (p : ℝ) ^ (a + i) / (p : ℝ) ^ m)

private lemma F_cast_nat {p m a b : ℕ} [Fact p.Prime] (hab : a + b ≤ m) :
    ((∏ i ∈ Finset.range b, (p ^ m - p ^ (a + i)) : ℕ) : ℝ) / ((p : ℝ) ^ m) ^ b = F p m a b := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpm : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have hpow : ((p : ℝ) ^ m) ^ b = ∏ _i ∈ Finset.range b, ((p : ℝ) ^ m) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [Nat.cast_prod, hpow, ← Finset.prod_div_distrib]
  simp only [F]
  refine Finset.prod_congr rfl fun i hi => ?_
  have him : a + i ≤ m := by
    have := Finset.mem_range.1 hi; omega
  have hle : p ^ (a + i) ≤ p ^ m := Nat.pow_le_pow_right (Fact.out : p.Prime).pos him
  rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, sub_div, div_self (ne_of_gt hpm)]

private lemma F_mul_split {p m r : ℕ} (hrm : r ≤ m) :
    F p m 0 r * F p m r (m - r) = F p m 0 m := by
  simp only [F, zero_add]
  have h1 : ∏ i ∈ Finset.range (r + (m - r)), (1 - (p : ℝ) ^ i / (p : ℝ) ^ m) =
      (∏ i ∈ Finset.range r, (1 - (p : ℝ) ^ i / (p : ℝ) ^ m)) *
      ∏ i ∈ Finset.range (m - r), (1 - (p : ℝ) ^ (r + i) / (p : ℝ) ^ m) :=
    Finset.prod_range_add (fun i => 1 - (p : ℝ) ^ i / (p : ℝ) ^ m) r (m - r)
  rw [Nat.add_sub_of_le hrm] at h1
  exact h1.symm

private lemma F_nonneg {p m a b : ℕ} [Fact p.Prime] (hab : a + b ≤ m) : 0 ≤ F p m a b := by
  refine Finset.prod_nonneg fun i hi => ?_
  have him : a + i ≤ m := by have := Finset.mem_range.1 hi; omega
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hpow : (p : ℝ) ^ (a + i) ≤ (p : ℝ) ^ m := pow_le_pow_right₀ hp1 him
  have hpm : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by linarith) m
  have hdiv : (p : ℝ) ^ (a + i) / (p : ℝ) ^ m ≤ 1 := (div_le_one hpm).2 hpow
  linarith

private lemma F_le_one_sub_inv {p m r : ℕ} [Fact p.Prime] (hrm : r < m) :
    F p m r (m - r) ≤ 1 - 1 / (p : ℝ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hmr : m - r = (m - r - 1) + 1 := by omega
  simp only [F]
  rw [hmr, Finset.prod_range_succ]
  have hlast : 1 - (p : ℝ) ^ (r + (m - r - 1)) / (p : ℝ) ^ m = 1 - 1 / (p : ℝ) := by
    have hexp : r + (m - r - 1) + 1 = m := by omega
    have hpow : (p : ℝ) ^ m = (p : ℝ) ^ (r + (m - r - 1)) * (p : ℝ) := by
      conv_lhs => rw [← hexp]
      rw [pow_succ]
    rw [hpow]
    have hpow_ne : (p : ℝ) ^ (r + (m - r - 1)) ≠ 0 := ne_of_gt (pow_pos hp _)
    field_simp [hpow_ne, ne_of_gt hp]
  rw [hlast]
  have hpref_le : ∏ i ∈ Finset.range (m - r - 1), (1 - (p : ℝ) ^ (r + i) / (p : ℝ) ^ m) ≤ 1 := by
    refine Finset.prod_le_one (fun i hi => ?_) (fun i _ => ?_)
    · have him : r + i ≤ m := by have := Finset.mem_range.1 hi; omega
      have hpow : (p : ℝ) ^ (r + i) ≤ (p : ℝ) ^ m := pow_le_pow_right₀ hp1 him
      have hdiv : (p : ℝ) ^ (r + i) / (p : ℝ) ^ m ≤ 1 := (div_le_one (pow_pos hp m)).2 hpow
      linarith
    · have hnn : 0 ≤ (p : ℝ) ^ (r + i) / (p : ℝ) ^ m := by positivity
      linarith
  have hlast_nn : 0 ≤ 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 := (div_le_one hp).2 hp1
    linarith
  nlinarith

private lemma one_sub_F_zero_le {p m r : ℕ} [Fact p.Prime] (hrm : r < m) :
    1 - F p m 0 r ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpm : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  simp only [F, zero_add]
  have h1 : 1 - ∏ i ∈ Finset.range r, (1 - (p : ℝ) ^ i / (p : ℝ) ^ m) ≤
      ∑ i ∈ Finset.range r, (p : ℝ) ^ i / (p : ℝ) ^ m := by
    refine one_sub_prod_le_sum (Finset.range r) (fun i => (p : ℝ) ^ i / (p : ℝ) ^ m)
      (fun i _ => by positivity) (fun i hi => ?_)
    have him : i ≤ m := by have := Finset.mem_range.1 hi; omega
    exact (div_le_one hpm).2 (pow_le_pow_right₀ (le_of_lt hp1) him)
  have hgeom : (∑ i ∈ Finset.range r, (p : ℝ) ^ i) * ((p : ℝ) - 1) = (p : ℝ) ^ r - 1 :=
    geom_sum_mul (p : ℝ) r
  have hsum : ∑ i ∈ Finset.range r, (p : ℝ) ^ i / (p : ℝ) ^ m =
      ((p : ℝ) ^ r - 1) / ((p : ℝ) ^ m * ((p : ℝ) - 1)) := by
    rw [← Finset.sum_div]
    have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [ne_of_gt hpm, hpm1]
    linarith [hgeom]
  have hpr_le : (p : ℝ) ^ r ≤ (p : ℝ) ^ (m - 1) :=
    pow_le_pow_right₀ (le_of_lt hp1) (by omega)
  have hnum : (p : ℝ) ^ r - 1 ≤ (p : ℝ) ^ (m - 1) := by linarith
  have hden_pos : 0 < (p : ℝ) ^ m * ((p : ℝ) - 1) := mul_pos hpm (by linarith)
  have hbound : ((p : ℝ) ^ r - 1) / ((p : ℝ) ^ m * ((p : ℝ) - 1)) ≤
      (p : ℝ) ^ (m - 1) / ((p : ℝ) ^ m * ((p : ℝ) - 1)) :=
    div_le_div_of_nonneg_right hnum (le_of_lt hden_pos)
  have hsimp : (p : ℝ) ^ (m - 1) / ((p : ℝ) ^ m * ((p : ℝ) - 1)) =
      1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    have hm1 : (m - 1) + 1 = m := by omega
    have hpow : (p : ℝ) ^ m = (p : ℝ) ^ (m - 1) * (p : ℝ) := by
      conv_lhs => rw [← hm1]
      rw [pow_succ]
    rw [hpow]
    have hne : (p : ℝ) ^ (m - 1) ≠ 0 := ne_of_gt (pow_pos hp _)
    have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hne, ne_of_gt hp, hpm1]
  linarith

/-- Exact count of inputs making `selected D x` singular. -/
private lemma card_singular_one {p n : ℕ} [Fact p.Prime] (x : Assignment n) :
    ((Finset.univ.filter fun D : Input p n => (selected D x).det = 0).card : ℝ) /
      (Fintype.card (Input p n) : ℝ) = 1 - F p (n + 1) 0 (n + 1) := by
  let m := n + 1
  let e : Input p n ≃ Matrix (Fin m) (Fin m) (ZMod p) × Matrix (Fin m) (Fin m) (ZMod p) :=
    { toFun := fun D => (selected D x, D.2)
      invFun := fun P => (fun i j => P.1 i j - if x i then P.2 i j else 0, P.2)
      left_inv := fun ⟨A, B⟩ => by
        ext i j <;> simp [selected]
      right_inv := fun ⟨M, B⟩ => by
        ext i j <;> simp [selected] }
  have hcard_eq : (Finset.univ.filter fun D : Input p n => (selected D x).det = 0).card =
      (Finset.univ.filter fun M : Matrix (Fin m) (Fin m) (ZMod p) => M.det = 0).card *
      Fintype.card (Matrix (Fin m) (Fin m) (ZMod p)) := by
    rw [← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij (fun D _ => e D) ?_ ?_ ?_
    · intro D hD
      exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hD).2⟩,
        Finset.mem_univ _⟩
    · intro D₁ _ D₂ _ h; exact e.injective h
    · rintro ⟨M, B⟩ hMB
      refine ⟨e.symm (M, B), ?_, e.apply_symm_apply _⟩
      have hM0 : M.det = 0 := (Finset.mem_filter.1 (Finset.mem_product.1 hMB).1).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have hsel : selected (e.symm (M, B)) x = M := congrArg Prod.fst (e.apply_symm_apply (M, B))
      rw [hsel]; exact hM0
  have hcard_gl : (Finset.univ.filter fun M : Matrix (Fin m) (Fin m) (ZMod p) => M.det ≠ 0).card =
      ∏ i ∈ Finset.range m, (p ^ m - p ^ i) := by
    have h1 := card_extend_indep (p := p) (m := m) m (⊥ : Submodule (ZMod p) (Fin m → ZMod p))
    simp only [finrank_bot, zero_add, disjoint_bot_right, and_true] at h1
    rw [← h1]
    refine Finset.card_bij (fun M _ => fun i => M i) ?_ ?_ ?_
    · intro M hM
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (det_ne_zero_iff_row_li M).1 (Finset.mem_filter.1 hM).2⟩
    · intro M₁ _ M₂ _ h; ext i j; exact congrFun (congrFun h i) j
    · intro u hu
      exact ⟨Matrix.of u, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (det_ne_zero_iff_row_li (Matrix.of u)).2 (Finset.mem_filter.1 hu).2⟩, rfl⟩
  have hcard_mat : Fintype.card (Matrix (Fin m) (Fin m) (ZMod p)) = (p ^ m) ^ m := by
    change Fintype.card (Fin m → Fin m → ZMod p) = (p ^ m) ^ m
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hcard_in : Fintype.card (Input p n) = (p ^ m) ^ m * (p ^ m) ^ m := by
    change Fintype.card (Matrix (Fin m) (Fin m) (ZMod p) × Matrix (Fin m) (Fin m) (ZMod p)) = _
    rw [Fintype.card_prod, hcard_mat]
  have hsing_add : (Finset.univ.filter fun M : Matrix (Fin m) (Fin m) (ZMod p) => M.det = 0).card +
      (Finset.univ.filter fun M : Matrix (Fin m) (Fin m) (ZMod p) => M.det ≠ 0).card =
      (p ^ m) ^ m := by
    rw [← hcard_mat, ← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not _
  have hgl_le : ∏ i ∈ Finset.range m, (p ^ m - p ^ i) ≤ (p ^ m) ^ m := by
    rw [← hcard_gl]; omega
  have hsing : ((Finset.univ.filter fun M : Matrix (Fin m) (Fin m) (ZMod p) => M.det = 0).card : ℝ) =
      ((p : ℝ) ^ m) ^ m - ((∏ i ∈ Finset.range m, (p ^ m - p ^ i) : ℕ) : ℝ) := by
    have hnat : (Finset.univ.filter fun M : Matrix (Fin m) (Fin m) (ZMod p) => M.det = 0).card =
        (p ^ m) ^ m - ∏ i ∈ Finset.range m, (p ^ m - p ^ i) := by omega
    rw [hnat, Nat.cast_sub hgl_le]
    push_cast; rfl
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hden_ne : ((p : ℝ) ^ m) ^ m ≠ 0 := ne_of_gt (pow_pos (pow_pos hp m) m)
  have hF : ((∏ i ∈ Finset.range m, (p ^ m - p ^ i) : ℕ) : ℝ) / ((p : ℝ) ^ m) ^ m = F p m 0 m := by
    simpa only [zero_add] using F_cast_nat (p := p) (m := m) (a := 0) (b := m) (by omega)
  rw [hcard_eq, Nat.cast_mul, hcard_in, hcard_mat, hsing, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  rw [mul_div_mul_right _ _ hden_ne, sub_div, div_self hden_ne, hF]

/-- Linear independence of a matrix's rows split across a subset `I` and its complement `Iᶜ`. -/
private lemma row_li_iff_split {p m : ℕ} [Fact p.Prime] {r : ℕ}
    (I : Finset (Fin m)) (eS : Fin r ≃ I) (eD : Fin (m - r) ≃ (Iᶜ : Finset (Fin m)))
    (M : Matrix (Fin m) (Fin m) (ZMod p)) :
    LinearIndependent (ZMod p) (fun i : Fin m => M i) ↔
      LinearIndependent (ZMod p) (fun a : Fin r => M (eS a).1) ∧
      LinearIndependent (ZMod p) (fun b : Fin (m - r) => M (eD b).1) ∧
      Disjoint
        (Submodule.span (ZMod p) (Set.range fun b : Fin (m - r) => M (eD b).1))
        (Submodule.span (ZMod p) (Set.range fun a : Fin r => M (eS a).1)) := by
  let eSum : Fin r ⊕ Fin (m - r) ≃ Fin m :=
    (Equiv.sumCongr eS eD).trans
      { toFun := fun s => match s with | Sum.inl a => a.1 | Sum.inr b => b.1
        invFun := fun i => if hi : i ∈ I then Sum.inl ⟨i, hi⟩ else Sum.inr ⟨i, Finset.mem_compl.2 hi⟩
        left_inv := fun s => by
          cases s with
          | inl a => simp [a.2]
          | inr b =>
            have hb : b.1 ∉ I := Finset.mem_compl.1 b.2
            simp [hb]
        right_inv := fun i => by by_cases hi : i ∈ I <;> simp [hi] }
  have hcomp : LinearIndependent (ZMod p) (fun i : Fin m => M i) ↔
      LinearIndependent (ZMod p) (fun s : Fin r ⊕ Fin (m - r) => M (eSum s)) := by
    constructor
    · intro h; exact h.comp eSum eSum.injective
    · intro h
      have := h.comp eSum.symm eSum.symm.injective
      simpa [Function.comp_def] using this
  rw [hcomp]
  have hsum_eq : (fun s : Fin r ⊕ Fin (m - r) => M (eSum s)) =
      Sum.elim (fun a : Fin r => M (eS a).1) (fun b : Fin (m - r) => M (eD b).1) := by
    ext s j; cases s <;> rfl
  rw [hsum_eq, linearIndependent_sum]
  tauto

/-- Exact pair probability for distinct assignments `x ≠ y` agreeing on `r ≤ n` rows. -/
private lemma card_singular_pair_le {p n : ℕ} [Fact p.Prime] {x y : Assignment n} (hxy : x ≠ y) :
    ((Finset.univ.filter fun D : Input p n =>
        (selected D x).det = 0 ∧ (selected D y).det = 0).card : ℝ) /
      (Fintype.card (Input p n) : ℝ) ≤
    (1 - F p (n + 1) 0 (n + 1)) ^ 2 + 1 / (p : ℝ) ^ 2 := by
  let m := n + 1
  let V := Fin m → ZMod p
  let I : Finset (Fin m) := Finset.univ.filter fun i => x i = y i
  let r : ℕ := I.card
  have hrm : r < m := by
    have hex : ∃ i : Fin m, x i ≠ y i := by
      by_contra h
      apply hxy; ext i; by_contra hi; exact h ⟨i, hi⟩
    rcases hex with ⟨i₀, hi₀⟩
    have hss : I ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_of_subset (Finset.subset_univ I)]
      refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
      simp [I, hi₀]
    simpa [r] using Finset.card_lt_card hss
  have hIc_card : Iᶜ.card = m - r := by
    rw [Finset.card_compl, Fintype.card_fin]
  let eS : Fin r ≃ I := (Fintype.equivFinOfCardEq (by simp [r])).symm
  let eD : Fin (m - r) ≃ (Iᶜ : Finset (Fin m)) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hIc_card])).symm
  -- Explicit bijection Input p n ≃ (Fin r → V) × (Fin r → V) × (Fin (m - r) → V) × (Fin (m - r) → V)
  let eIdx : Fin m ≃ Fin r ⊕ Fin (m - r) :=
    { toFun := fun i =>
        if hi : i ∈ I then Sum.inl (eS.symm ⟨i, hi⟩)
        else Sum.inr (eD.symm ⟨i, Finset.mem_compl.2 hi⟩)
      invFun := fun s => match s with | Sum.inl a => (eS a).1 | Sum.inr b => (eD b).1
      left_inv := fun i => by by_cases hi : i ∈ I <;> simp [hi]
      right_inv := fun s => by
        cases s with
        | inl a => simp [(eS a).2]
        | inr b =>
          have hb : (eD b).1 ∉ I := Finset.mem_compl.1 (eD b).2
          simp [hb] }
  let Φ : Input p n ≃ (Fin r → V) × (Fin r → V) × (Fin (m - r) → V) × (Fin (m - r) → V) :=
    { toFun := fun D =>
        (fun a => selected D x (eS a).1,
         fun a => D.2 (eS a).1,
         fun b => selected D x (eD b).1,
         fun b => selected D y (eD b).1)
      invFun := fun ⟨uS, bS, wX, wY⟩ =>
        (fun i => match eIdx i with
          | Sum.inl a => fun j => uS a j - if x i then bS a j else 0
          | Sum.inr b => if x i then wY b else wX b,
         fun i => match eIdx i with
          | Sum.inl a => bS a
          | Sum.inr b => fun j => if x i then wX b j - wY b j else wY b j - wX b j)
      left_inv := fun ⟨A, B⟩ => by
        ext i j
        · by_cases hi : i ∈ I
          · simp [eIdx, hi, selected]
          · have hxyi : x i ≠ y i := by
              intro h; exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
            simp only [eIdx, Equiv.coe_fn_mk, dif_neg hi, Equiv.apply_symm_apply]
            cases hx : x i <;> cases hy : y i <;> simp [selected, hx, hy] at hxyi ⊢
        · by_cases hi : i ∈ I
          · simp [eIdx, hi]
          · have hxyi : x i ≠ y i := by
              intro h; exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
            simp only [eIdx, Equiv.coe_fn_mk, dif_neg hi, Equiv.apply_symm_apply]
            cases hx : x i <;> cases hy : y i <;> simp [selected, hx, hy] at hxyi ⊢
      right_inv := fun ⟨uS, bS, wX, wY⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · ext a j
          have ha : (eS a).1 ∈ I := (eS a).2
          simp [selected, eIdx, ha]
        · ext a j
          have ha : (eS a).1 ∈ I := (eS a).2
          simp [eIdx, ha]
        · ext b j
          have hb : (eD b).1 ∉ I := Finset.mem_compl.1 (eD b).2
          have hxyb : x (eD b).1 ≠ y (eD b).1 := by
            intro h; exact hb (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
          simp only [selected, eIdx, Equiv.coe_fn_mk, dif_neg hb, Subtype.coe_eta, Equiv.symm_apply_apply]
          cases hx : x (eD b).1 <;> cases hy : y (eD b).1 <;> simp [hx, hy] at hxyb ⊢
        · ext b j
          have hb : (eD b).1 ∉ I := Finset.mem_compl.1 (eD b).2
          have hxyb : x (eD b).1 ≠ y (eD b).1 := by
            intro h; exact hb (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
          simp only [selected, eIdx, Equiv.coe_fn_mk, dif_neg hb, Subtype.coe_eta, Equiv.symm_apply_apply]
          cases hx : x (eD b).1 <;> cases hy : y (eD b).1 <;> simp [hx, hy] at hxyb ⊢ }
  -- Characterize the singular pair condition under Φ
  let Ext (u : Fin r → V) (w : Fin (m - r) → V) : Prop :=
    LinearIndependent (ZMod p) w ∧
    Disjoint (Submodule.span (ZMod p) (Set.range w)) (Submodule.span (ZMod p) (Set.range u))
  have hcond : ∀ D : Input p n,
      ((selected D x).det = 0 ∧ (selected D y).det = 0) ↔
      let P := Φ D
      ¬ (LinearIndependent (ZMod p) P.1 ∧ Ext P.1 P.2.2.1) ∧
      ¬ (LinearIndependent (ZMod p) P.1 ∧ Ext P.1 P.2.2.2) := by
    intro D
    have hsame : ∀ a : Fin r, selected D y (eS a).1 = selected D x (eS a).1 := by
      intro a
      have ha : x (eS a).1 = y (eS a).1 := (Finset.mem_filter.1 (eS a).2).2
      ext j; simp [selected, ha]
    have hx_iff : (selected D x).det = 0 ↔ ¬ (LinearIndependent (ZMod p) (Φ D).1 ∧ Ext (Φ D).1 (Φ D).2.2.1) := by
      rw [← not_ne_iff, det_ne_zero_iff_row_li, row_li_iff_split I eS eD]
      rfl
    have hy_iff : (selected D y).det = 0 ↔ ¬ (LinearIndependent (ZMod p) (Φ D).1 ∧ Ext (Φ D).1 (Φ D).2.2.2) := by
      rw [← not_ne_iff, det_ne_zero_iff_row_li, row_li_iff_split I eS eD]
      have hfun : (fun a : Fin r => selected D y (eS a).1) = (Φ D).1 := funext hsame
      rw [hfun]; rfl
    exact and_congr hx_iff hy_iff
  -- Count via Φ by summing over uS : Fin r → V
  let S_shared : Finset (Fin r → V) := Finset.univ.filter fun u => LinearIndependent (ZMod p) u
  have hcard_shared : S_shared.card = ∏ i ∈ Finset.range r, (p ^ m - p ^ i) := by
    have h1 := card_extend_indep (p := p) (m := m) r (⊥ : Submodule (ZMod p) V)
    simp only [finrank_bot, zero_add, disjoint_bot_right, and_true] at h1
    exact h1
  have hcard_ext : ∀ u ∈ S_shared,
      (Finset.univ.filter fun w : Fin (m - r) → V => Ext u w).card =
      ∏ i ∈ Finset.range (m - r), (p ^ m - p ^ (r + i)) := by
    intro u hu
    have hli : LinearIndependent (ZMod p) u := (Finset.mem_filter.1 hu).2
    have h1 := card_extend_indep (p := p) (m := m) (m - r) (Submodule.span (ZMod p) (Set.range u))
    rw [finrank_span_eq_card hli, Fintype.card_fin] at h1
    exact h1
  have hcard_u : Fintype.card (Fin r → V) = (p ^ m) ^ r := by
    simp [V, ZMod.card]
  have hcard_w : Fintype.card (Fin (m - r) → V) = (p ^ m) ^ (m - r) := by
    simp [V, ZMod.card]
  let C_sh : ℕ := ∏ i ∈ Finset.range r, (p ^ m - p ^ i)
  let C_ex : ℕ := ∏ i ∈ Finset.range (m - r), (p ^ m - p ^ (r + i))
  have hpair_card :
      (Finset.univ.filter fun D : Input p n => (selected D x).det = 0 ∧ (selected D y).det = 0).card =
      (((p ^ m) ^ r - C_sh) * ((p ^ m) ^ (m - r)) ^ 2 +
        C_sh * ((p ^ m) ^ (m - r) - C_ex) ^ 2) * (p ^ m) ^ r := by
    -- Transfer count along Φ
    let T := Finset.univ.filter fun P : (Fin r → V) × (Fin r → V) × (Fin (m - r) → V) × (Fin (m - r) → V) =>
      ¬ (LinearIndependent (ZMod p) P.1 ∧ Ext P.1 P.2.2.1) ∧
      ¬ (LinearIndependent (ZMod p) P.1 ∧ Ext P.1 P.2.2.2)
    have hT_eq : (Finset.univ.filter fun D : Input p n =>
        (selected D x).det = 0 ∧ (selected D y).det = 0).card = T.card := by
      refine Finset.card_bij (fun D _ => Φ D) ?_ ?_ ?_
      · intro D hD
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hcond D).1 (Finset.mem_filter.1 hD).2⟩
      · intro D₁ _ D₂ _ h; exact Φ.injective h
      · intro P hP
        refine ⟨Φ.symm P, ?_, Φ.apply_symm_apply P⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [hcond, Φ.apply_symm_apply]
        exact (Finset.mem_filter.1 hP).2
    rw [hT_eq]
    -- Count T by fiber over uS : Fin r → V
    have hT_sum : T.card = ∑ u : Fin r → V,
        (if LinearIndependent (ZMod p) u then ((p ^ m) ^ (m - r) - C_ex) ^ 2
         else ((p ^ m) ^ (m - r)) ^ 2) * (p ^ m) ^ r := by
      have hfib : T.card = ∑ u : Fin r → V,
          (Finset.univ.filter fun Q : (Fin r → V) × (Fin (m - r) → V) × (Fin (m - r) → V) =>
            ¬ (LinearIndependent (ZMod p) u ∧ Ext u Q.2.1) ∧
            ¬ (LinearIndependent (ZMod p) u ∧ Ext u Q.2.2)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun P _ => ⟨P.1, P.2⟩) ?_ ?_ ?_
        · intro P hP
          exact Finset.mem_sigma.2 ⟨Finset.mem_univ _,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hP).2⟩⟩
        · intro P₁ _ P₂ _ h
          exact Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h)
        · rintro ⟨u, Q⟩ huQ
          exact ⟨(u, Q), Finset.mem_filter.2 ⟨Finset.mem_univ _,
            (Finset.mem_filter.1 (Finset.mem_sigma.1 huQ).2).2⟩, rfl⟩
      rw [hfib]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : LinearIndependent (ZMod p) u
      · rw [if_pos hu]
        let badW : Finset (Fin (m - r) → V) := Finset.univ.filter fun w => ¬ Ext u w
        have hbadW_card : badW.card = (p ^ m) ^ (m - r) - C_ex := by
          have hgood := hcard_ext u (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩)
          change (Finset.univ.filter (Ext u)).card = C_ex at hgood
          have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (m - r) → V))) (p := Ext u)
          rw [Finset.card_univ, hcard_w] at hadd
          change (Finset.univ.filter (Ext u)).card + badW.card = (p ^ m) ^ (m - r) at hadd
          omega
        have hprod : (Finset.univ.filter fun Q : (Fin r → V) × (Fin (m - r) → V) × (Fin (m - r) → V) =>
            ¬ (LinearIndependent (ZMod p) u ∧ Ext u Q.2.1) ∧
            ¬ (LinearIndependent (ZMod p) u ∧ Ext u Q.2.2)) =
            Finset.univ ×ˢ (badW ×ˢ badW) := by
          ext ⟨b, wx, wy⟩
          simp [badW, hu]
        rw [hprod, Finset.card_product, Finset.card_product, Finset.card_univ, hcard_u, hbadW_card]
        ring
      · rw [if_neg hu]
        have hall : (Finset.univ.filter fun Q : (Fin r → V) × (Fin (m - r) → V) × (Fin (m - r) → V) =>
            ¬ (LinearIndependent (ZMod p) u ∧ Ext u Q.2.1) ∧
            ¬ (LinearIndependent (ZMod p) u ∧ Ext u Q.2.2)) = Finset.univ := by
          ext Q; simp [hu]
        rw [hall, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, hcard_u, hcard_w]
        ring
    rw [hT_sum, ← Finset.sum_mul]
    congr 1
    rw [← Finset.sum_add_sum_compl S_shared]
    have h1 : ∑ u ∈ S_shared,
        (if LinearIndependent (ZMod p) u then ((p ^ m) ^ (m - r) - C_ex) ^ 2
         else ((p ^ m) ^ (m - r)) ^ 2) = C_sh * ((p ^ m) ^ (m - r) - C_ex) ^ 2 := by
      have hcongr : ∑ u ∈ S_shared,
          (if LinearIndependent (ZMod p) u then ((p ^ m) ^ (m - r) - C_ex) ^ 2
           else ((p ^ m) ^ (m - r)) ^ 2) =
          ∑ _u ∈ S_shared, ((p ^ m) ^ (m - r) - C_ex) ^ 2 :=
        Finset.sum_congr rfl fun u hu => by rw [if_pos (Finset.mem_filter.1 hu).2]
      rw [hcongr, Finset.sum_const, smul_eq_mul, hcard_shared]
    have h2 : ∑ u ∈ S_sharedᶜ,
        (if LinearIndependent (ZMod p) u then ((p ^ m) ^ (m - r) - C_ex) ^ 2
         else ((p ^ m) ^ (m - r)) ^ 2) = ((p ^ m) ^ r - C_sh) * ((p ^ m) ^ (m - r)) ^ 2 := by
      have hcongr : ∑ u ∈ S_sharedᶜ,
          (if LinearIndependent (ZMod p) u then ((p ^ m) ^ (m - r) - C_ex) ^ 2
           else ((p ^ m) ^ (m - r)) ^ 2) =
          ∑ _u ∈ S_sharedᶜ, ((p ^ m) ^ (m - r)) ^ 2 := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hnot : ¬ LinearIndependent (ZMod p) u := by
          intro h; exact (Finset.mem_compl.1 hu) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        rw [if_neg hnot]
      have hcompl_card : S_sharedᶜ.card = (p ^ m) ^ r - C_sh := by
        rw [Finset.card_compl, hcard_u, hcard_shared]
      rw [hcongr, Finset.sum_const, smul_eq_mul, hcompl_card]
    rw [h1, h2, add_comm]
  -- Convert exact count to real probability and bound it
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpm_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have hpmr_pos : (0 : ℝ) < ((p : ℝ) ^ m) ^ r := pow_pos hpm_pos r
  have hpmmr_pos : (0 : ℝ) < ((p : ℝ) ^ m) ^ (m - r) := pow_pos hpm_pos (m - r)
  have hCsh_le : C_sh ≤ (p ^ m) ^ r := by
    change ∏ i ∈ Finset.range r, (p ^ m - p ^ i) ≤ (p ^ m) ^ r
    rw [← hcard_u, ← hcard_shared]
    exact Finset.card_le_univ _
  have hCex_le : C_ex ≤ (p ^ m) ^ (m - r) := by
    have h1 := card_extend_indep (p := p) (m := m) (m - r)
      (Submodule.span (ZMod p) (Set.range (fun i : Fin r => Pi.single (Fin.castLE (le_of_lt hrm) i) (1 : ZMod p))))
    have hli_std : LinearIndependent (ZMod p)
        (fun i : Fin r => (Pi.single (Fin.castLE (le_of_lt hrm) i) (1 : ZMod p) : V)) :=
      (Pi.linearIndependent_single_one (Fin m) (ZMod p)).comp
        (Fin.castLE (le_of_lt hrm)) (Fin.castLE_injective _)
    rw [finrank_span_eq_card hli_std, Fintype.card_fin] at h1
    change _ = C_ex at h1
    rw [← h1, ← hcard_w]
    exact Finset.card_le_univ _
  have htot_eq : (Fintype.card (Input p n) : ℝ) =
      (((p : ℝ) ^ m) ^ r) * (((p : ℝ) ^ m) ^ (m - r)) ^ 2 * (((p : ℝ) ^ m) ^ r) := by
    have hcard_in : Fintype.card (Input p n) = ((p ^ m) ^ m) * ((p ^ m) ^ m) := by
      change Fintype.card ((Fin m → Fin m → ZMod p) × (Fin m → Fin m → ZMod p)) = _
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [hcard_in]
    push_cast
    have hsplit : ((p : ℝ) ^ m) ^ m = ((p : ℝ) ^ m) ^ r * ((p : ℝ) ^ m) ^ (m - r) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hrm)]
    rw [hsplit]; ring
  have hprob_exact :
      ((Finset.univ.filter fun D : Input p n =>
          (selected D x).det = 0 ∧ (selected D y).det = 0).card : ℝ) /
        (Fintype.card (Input p n) : ℝ) =
      (1 - F p m 0 r) + F p m 0 r * (1 - F p m r (m - r)) ^ 2 := by
    rw [hpair_card, htot_eq]
    have hcast_sh : (((p ^ m) ^ r - C_sh : ℕ) : ℝ) = ((p : ℝ) ^ m) ^ r - (C_sh : ℝ) := by
      rw [Nat.cast_sub hCsh_le]; push_cast; rfl
    have hcast_ex : (((p ^ m) ^ (m - r) - C_ex : ℕ) : ℝ) = ((p : ℝ) ^ m) ^ (m - r) - (C_ex : ℝ) := by
      rw [Nat.cast_sub hCex_le]; push_cast; rfl
    have hFsh : (C_sh : ℝ) / ((p : ℝ) ^ m) ^ r = F p m 0 r := by
      simpa only [C_sh, zero_add] using F_cast_nat (p := p) (m := m) (a := 0) (b := r) (by omega)
    have hFex : (C_ex : ℝ) / ((p : ℝ) ^ m) ^ (m - r) = F p m r (m - r) :=
      F_cast_nat (p := p) (m := m) (a := r) (b := m - r) (by omega)
    push_cast
    rw [hcast_sh, hcast_ex, ← hFsh, ← hFex]
    field_simp [ne_of_gt hpmr_pos, ne_of_gt hpmmr_pos]
  rw [hprob_exact]
  -- Algebraic rewrite: (1 - a) + a (1 - b)^2 = (1 - a b)^2 + (a b) * b * (1 - a)
  have hmul := F_mul_split (p := p) (m := m) (r := r) (le_of_lt hrm)
  have halg : (1 - F p m 0 r) + F p m 0 r * (1 - F p m r (m - r)) ^ 2 =
      (1 - F p m 0 m) ^ 2 + F p m 0 m * F p m r (m - r) * (1 - F p m 0 r) := by
    rw [← hmul]; ring
  rw [halg]
  have hF0m_nn : 0 ≤ F p m 0 m := F_nonneg (by omega)
  have hF0m_le1 : F p m 0 m ≤ 1 := by
    have := F_le_one_sub_inv (p := p) (m := m) (r := 0) (by omega)
    have h1 : 0 ≤ 1 / (p : ℝ) := by positivity
    simpa [Nat.sub_zero] using this.trans (by linarith)
  have hFex_nn : 0 ≤ F p m r (m - r) := F_nonneg (by omega)
  have hFex_le : F p m r (m - r) ≤ 1 - 1 / (p : ℝ) := F_le_one_sub_inv hrm
  have h1Fsh_le : 1 - F p m 0 r ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := one_sub_F_zero_le hrm
  have h1Fsh_nn : 0 ≤ 1 - F p m 0 r := by
    have hle : F p m 0 r ≤ 1 := by
      refine Finset.prod_le_one (fun i hi => ?_) (fun i _ => ?_)
      · have him : i ≤ m := by have := Finset.mem_range.1 hi; omega
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
        have hdiv : (p : ℝ) ^ (0 + i) / (p : ℝ) ^ m ≤ 1 := by
          simp only [zero_add]
          exact (div_le_one hpm_pos).2 (pow_le_pow_right₀ hp1 him)
        linarith
      · have : 0 ≤ (p : ℝ) ^ (0 + i) / (p : ℝ) ^ m := by positivity
        linarith
    linarith
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hprod_bound : F p m 0 m * F p m r (m - r) * (1 - F p m 0 r) ≤ 1 / (p : ℝ) ^ 2 := by
    calc F p m 0 m * F p m r (m - r) * (1 - F p m 0 r)
        ≤ 1 * (1 - 1 / (p : ℝ)) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
          have h12 : F p m 0 m * F p m r (m - r) ≤ 1 * (1 - 1 / (p : ℝ)) :=
            mul_le_mul hF0m_le1 hFex_le hFex_nn zero_le_one
          exact mul_le_mul h12 h1Fsh_le h1Fsh_nn (by
            have : 1 / (p : ℝ) ≤ 1 := (div_le_one hp).2 (le_of_lt hp1); linarith)
      _ = 1 / (p : ℝ) ^ 2 := by
          have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
          field_simp [ne_of_gt hp, hpm1]
  linarith

lemma main_proof :
    ∀ (p n : ℕ) [Fact p.Prime], p ≤ 2 ^ (n + 1) →
      (∃ S : Finset (Assignment n), S.card = p) ∧
      ∀ S : Finset (Assignment n), S.card = p → (1 / 3 : ℝ) ≤ success (p := p) S := by
  intro p n hp_inst hle
  constructor
  · have hcard : (Finset.univ : Finset (Assignment n)).card = 2 ^ (n + 1) := by
      simp [Assignment]
    obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Assignment n))) (n := p) (by rw [hcard]; exact hle)
    exact ⟨S, hScard⟩
  · intro S hScard
    have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have hcard_in_pos : (0 : ℝ) < (Fintype.card (Input p n) : ℝ) := by
      have : 0 < Fintype.card (Input p n) := Fintype.card_pos_iff.2 ⟨(0, 0)⟩
      exact_mod_cast this
    let M : ℝ := (Fintype.card (Input p n) : ℝ)
    let q : ℝ := 1 - F p (n + 1) 0 (n + 1)
    have hq_ge : 1 / (p : ℝ) ≤ q := by
      have := F_le_one_sub_inv (p := p) (m := n + 1) (r := 0) (by omega)
      simp only [Nat.sub_zero] at this
      linarith
    let u : ℝ := (p : ℝ) * q
    have hu_ge : 1 ≤ u := by
      have h1 : (p : ℝ) * (1 / (p : ℝ)) ≤ (p : ℝ) * q := mul_le_mul_of_nonneg_left hq_ge (le_of_lt hp)
      have h2 : (p : ℝ) * (1 / (p : ℝ)) = 1 := by field_simp [ne_of_gt hp]
      linarith
    -- Define count function N(D) = #{x ∈ S | det(selected D x) = 0} and hit set A
    let N : Input p n → ℝ := fun D => ∑ x ∈ S, if (selected D x).det = 0 then (1 : ℝ) else 0
    let A : Finset (Input p n) := Finset.univ.filter fun D => ∃ x ∈ S, (selected D x).det = 0
    have hsuccess_eq : success (p := p) S = (A.card : ℝ) / M := by
      simp only [success, A, M, Finset.sum_boole]
    -- First moment: ∑ D, N D = M * u
    have hfirst : ∑ D : Input p n, N D = M * u := by
      calc ∑ D : Input p n, N D
          = ∑ x ∈ S, ∑ D : Input p n, (if (selected D x).det = 0 then (1 : ℝ) else 0) := by
            simp only [N]; rw [Finset.sum_comm]
        _ = ∑ x ∈ S, M * q := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have h1 := card_singular_one (p := p) (n := n) x
            have h2 : (∑ D : Input p n, if (selected D x).det = 0 then (1 : ℝ) else 0) =
                ((Finset.univ.filter fun D : Input p n => (selected D x).det = 0).card : ℝ) := by
              simp [Finset.sum_boole]
            rw [h2]
            have h3 := (div_eq_iff (ne_of_gt hcard_in_pos)).1 h1
            simpa [M, q, mul_comm] using h3
        _ = M * u := by
            rw [Finset.sum_const, nsmul_eq_mul, hScard]
            simp only [u]; ring
    -- Second moment: ∑ D, (N D)^2 ≤ M * (3 * u^2)
    have hsecond : ∑ D : Input p n, (N D) ^ 2 ≤ M * (3 * u ^ 2) := by
      have hexpand : ∑ D : Input p n, (N D) ^ 2 =
          (∑ x ∈ S, ((Finset.univ.filter fun D : Input p n => (selected D x).det = 0).card : ℝ)) +
          ∑ x ∈ S, ∑ y ∈ S.erase x,
            ((Finset.univ.filter fun D : Input p n =>
              (selected D x).det = 0 ∧ (selected D y).det = 0).card : ℝ) := by
        have hsq : ∀ D : Input p n, (N D) ^ 2 =
            (∑ x ∈ S, if (selected D x).det = 0 then (1 : ℝ) else 0) +
            ∑ x ∈ S, ∑ y ∈ S.erase x,
              if (selected D x).det = 0 ∧ (selected D y).det = 0 then (1 : ℝ) else 0 := by
          intro D
          simp only [N]
          rw [sq, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          have hsplit : ∀ x ∈ S,
              ∑ y ∈ S, (if (selected D x).det = 0 then (1 : ℝ) else 0) *
                (if (selected D y).det = 0 then (1 : ℝ) else 0) =
              (if (selected D x).det = 0 then (1 : ℝ) else 0) +
              ∑ y ∈ S.erase x, if (selected D x).det = 0 ∧ (selected D y).det = 0 then (1 : ℝ) else 0 := by
            intro x hx
            rw [← Finset.add_sum_erase _ _ hx]
            congr 1
            · split_ifs <;> norm_num
            · refine Finset.sum_congr rfl fun y _ => ?_
              split_ifs <;> simp_all
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
        simp_rw [hsq]
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => by simp [Finset.sum_boole]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => by simp [Finset.sum_boole]
      rw [hexpand]
      have hdiag : ∑ x ∈ S,
          ((Finset.univ.filter fun D : Input p n => (selected D x).det = 0).card : ℝ) = M * u := by
        have h1 : ∀ x ∈ S,
            ((Finset.univ.filter fun D : Input p n => (selected D x).det = 0).card : ℝ) = M * q := by
          intro x _
          have := (div_eq_iff (ne_of_gt hcard_in_pos)).1 (card_singular_one (p := p) (n := n) x)
          simpa [M, q, mul_comm] using this
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hScard]
        simp only [u]; ring
      have hoff : ∑ x ∈ S, ∑ y ∈ S.erase x,
          ((Finset.univ.filter fun D : Input p n =>
            (selected D x).det = 0 ∧ (selected D y).det = 0).card : ℝ) ≤
          ((p : ℝ) * ((p : ℝ) - 1)) * (M * (q ^ 2 + 1 / (p : ℝ) ^ 2)) := by
        have hterm : ∀ x ∈ S, ∀ y ∈ S.erase x,
            ((Finset.univ.filter fun D : Input p n =>
              (selected D x).det = 0 ∧ (selected D y).det = 0).card : ℝ) ≤
            M * (q ^ 2 + 1 / (p : ℝ) ^ 2) := by
          intro x _ y hy
          have hxy : x ≠ y := (Finset.mem_erase.1 hy).1.symm
          have hle_pair := card_singular_pair_le (p := p) (n := n) hxy
          have := (div_le_iff₀ hcard_in_pos).1 hle_pair
          simpa [M, q, mul_comm] using this
        calc ∑ x ∈ S, ∑ y ∈ S.erase x,
              ((Finset.univ.filter fun D : Input p n =>
                (selected D x).det = 0 ∧ (selected D y).det = 0).card : ℝ)
            ≤ ∑ x ∈ S, ∑ _y ∈ S.erase x, (M * (q ^ 2 + 1 / (p : ℝ) ^ 2)) :=
              Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hterm x hx y hy
          _ = ∑ x ∈ S, ((p - 1 : ℕ) : ℝ) * (M * (q ^ 2 + 1 / (p : ℝ) ^ 2)) := by
              refine Finset.sum_congr rfl fun x hx => ?_
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hx, hScard]
          _ = ((p : ℝ) * ((p : ℝ) - 1)) * (M * (q ^ 2 + 1 / (p : ℝ) ^ 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul, hScard,
                Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
              ring
      have hcomb : ((p : ℝ) * ((p : ℝ) - 1)) * (M * (q ^ 2 + 1 / (p : ℝ) ^ 2)) ≤
          M * (u ^ 2 + 1) := by
        have h1 : ((p : ℝ) * ((p : ℝ) - 1)) * (q ^ 2 + 1 / (p : ℝ) ^ 2) =
            (1 - 1 / (p : ℝ)) * (u ^ 2 + 1) := by
          simp only [u]; field_simp [ne_of_gt hp]
        have h2 : (1 - 1 / (p : ℝ)) * (u ^ 2 + 1) ≤ u ^ 2 + 1 := by
          have : 0 ≤ (1 / (p : ℝ)) * (u ^ 2 + 1) := by positivity
          linarith
        calc ((p : ℝ) * ((p : ℝ) - 1)) * (M * (q ^ 2 + 1 / (p : ℝ) ^ 2))
            = M * (((p : ℝ) * ((p : ℝ) - 1)) * (q ^ 2 + 1 / (p : ℝ) ^ 2)) := by ring
          _ = M * ((1 - 1 / (p : ℝ)) * (u ^ 2 + 1)) := by rw [h1]
          _ ≤ M * (u ^ 2 + 1) := mul_le_mul_of_nonneg_left h2 (le_of_lt hcard_in_pos)
      have h3u : M * u + M * (u ^ 2 + 1) ≤ M * (3 * u ^ 2) := by
        have : u + (u ^ 2 + 1) ≤ 3 * u ^ 2 := by nlinarith
        nlinarith [hcard_in_pos]
      linarith
    -- Paley-Zygmund via Cauchy-Schwarz on A
    have hsum_A : ∑ D ∈ A, N D = ∑ D : Input p n, N D := by
      refine Finset.sum_subset (Finset.subset_univ A) fun D _ hDA => ?_
      have hnone : ∀ x ∈ S, (selected D x).det ≠ 0 := by
        intro x hx h0
        exact hDA (Finset.mem_filter.2 ⟨Finset.mem_univ D, x, hx, h0⟩)
      refine Finset.sum_eq_zero fun x hx => by simp [hnone x hx]
    have hcs : (∑ D ∈ A, N D) ^ 2 ≤ (A.card : ℝ) * ∑ D ∈ A, (N D) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hsum_sq_le : ∑ D ∈ A, (N D) ^ 2 ≤ ∑ D : Input p n, (N D) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun D => sq_nonneg (N D)
    have hkey : (M * u) ^ 2 ≤ (A.card : ℝ) * (M * (3 * u ^ 2)) := by
      calc (M * u) ^ 2
          = (∑ D ∈ A, N D) ^ 2 := by rw [hsum_A, hfirst]
        _ ≤ (A.card : ℝ) * ∑ D ∈ A, (N D) ^ 2 := hcs
        _ ≤ (A.card : ℝ) * ∑ D : Input p n, (N D) ^ 2 :=
            mul_le_mul_of_nonneg_left hsum_sq_le (Nat.cast_nonneg _)
        _ ≤ (A.card : ℝ) * (M * (3 * u ^ 2)) :=
            mul_le_mul_of_nonneg_left hsecond (Nat.cast_nonneg _)
    rw [hsuccess_eq, le_div_iff₀ hcard_in_pos]
    have hu2_pos : 0 < u ^ 2 := by positivity
    have hMu2_pos : 0 < M * u ^ 2 := mul_pos hcard_in_pos hu2_pos
    nlinarith

end OMA.P_mo_392146

theorem OMA.solution : type_of% @OMA.S_mo_392146.main :=
  OMA.P_mo_392146.main_proof
