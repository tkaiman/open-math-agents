import OMAStatements.S_mo_120315

namespace OMA.P_mo_120315

open OMA.S_mo_120315
open scoped commutatorElement

/-!
## Lattice `L ⊆ ℤ^28` with order-56 automorphism `σ`

We realize `ℤ[x] / (x^28 + 1)` additively as `S := Fin 28 → ℤ`, with `shift k` acting as
multiplication by `x^k`. Modulo `7`, `x^28 + 1 = (x^2 - 3x + 1)^7 (x^2 + 3x + 1)^7`.
Let `π : S →+ ZMod 7 × ZMod 7` evaluate at the companion matrix `M` of `Q₁(x) = x^2 - 3x + 1`,
and let `L := π.ker`. We set `G := L ⋊_σ ℤ` and `H := L ⋊_{σ^3} ℤ`.
Then `G × ℤ ≅ H × ℤ` via `3 * 19 - 56 * 1 = 1`, while `G ≇ H` because the kernel of
`Q₁(σ)` on `L / 7 L` has at least `7^4` elements whereas the kernel of `Q₁(σ^(±3))` on `L / 7 L`
has at most `7^2` elements.
-/

abbrev S := Fin 28 → ℤ
abbrev S7 := Fin 28 → ZMod 7

/-- Multiplication by `x^k` in `ℤ[x] / (x^28 + 1)`, indexed by `Fin 28 → ℤ`. -/
def shift (k : ℤ) (v : S) : S := fun i =>
  let r : ℤ := ((i.val : ℤ) - k) % 56
  if h : r < 28 then v ⟨r.toNat, by omega⟩
  else -v ⟨(r - 28).toNat, by omega⟩

/-- Multiplication by `x^k` in `𝔽_7[x] / (x^28 + 1)`, indexed by `Fin 28 → ZMod 7`. -/
def shift7 (k : ℤ) (v : S7) : S7 := fun i =>
  let r : ℤ := ((i.val : ℤ) - k) % 56
  if h : r < 28 then v ⟨r.toNat, by omega⟩
  else -v ⟨(r - 28).toNat, by omega⟩

lemma shift_zero (v : S) : shift 0 v = v := by
  ext i
  simp only [shift, sub_zero]
  have hi : (i.val : ℤ) % 56 = i.val := Int.emod_eq_of_lt (by omega) (by omega)
  simp [hi, show (i.val : ℤ) < 28 by omega]

lemma shift_add_vec (k : ℤ) (u v : S) : shift k (u + v) = shift k u + shift k v := by
  ext i
  simp only [shift, Pi.add_apply]
  split_ifs <;> ring

lemma shift_zero_vec (k : ℤ) : shift k 0 = 0 := by
  ext i
  simp [shift]

lemma shift_neg_vec (k : ℤ) (v : S) : shift k (-v) = -shift k v := by
  ext i
  simp only [shift, Pi.neg_apply]
  split_ifs <;> ring

lemma shift_smul (k : ℤ) (c : ℤ) (v : S) : shift k (c • v) = c • shift k v := by
  ext i
  simp only [shift, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

lemma shift_apply_of_lt {k : ℤ} {v : S} {i : Fin 28} {r : ℤ}
    (hr : ((i.val : ℤ) - k) % 56 = r) (hlt : r < 28) :
    shift k v i = v ⟨r.toNat, by
      have := Int.emod_nonneg ((i.val : ℤ) - k) (by decide : (56 : ℤ) ≠ 0); omega⟩ := by
  simp only [shift, hr, hlt, ↓reduceDIte]

lemma shift_apply_of_ge {k : ℤ} {v : S} {i : Fin 28} {r : ℤ}
    (hr : ((i.val : ℤ) - k) % 56 = r) (hge : ¬ (r < 28)) :
    shift k v i = -v ⟨(r - 28).toNat, by
      have := Int.emod_lt_of_pos ((i.val : ℤ) - k) (by decide : (0 : ℤ) < 56); omega⟩ := by
  simp only [shift, hr, hge, ↓reduceDIte]

lemma shift_add (a b : ℤ) (v : S) : shift a (shift b v) = shift (a + b) v := by
  ext i
  set r1 : ℤ := ((i.val : ℤ) - a) % 56 with hr1
  set r3 : ℤ := ((i.val : ℤ) - (a + b)) % 56 with hr3
  have hr1_nn : 0 ≤ r1 := Int.emod_nonneg _ (by decide)
  have hr1_lt : r1 < 56 := Int.emod_lt_of_pos _ (by decide)
  have hr3_nn : 0 ≤ r3 := Int.emod_nonneg _ (by decide)
  have hr3_lt : r3 < 56 := Int.emod_lt_of_pos _ (by decide)
  by_cases h1 : r1 < 28
  · rw [shift_apply_of_lt hr1.symm h1]
    have hmod : (((⟨r1.toNat, by omega⟩ : Fin 28).val : ℤ) - b) % 56 = r3 := by
      change ((r1.toNat : ℤ) - b) % 56 = r3
      rw [Int.toNat_of_nonneg hr1_nn, hr1, hr3]
      have h : ((i.val : ℤ) - a) % 56 - b ≡ ((i.val : ℤ) - a) - b [ZMOD 56] :=
        (Int.mod_modEq _ _).sub_right b
      rw [Int.ModEq, sub_sub] at h
      exact h
    by_cases h3 : r3 < 28
    · rw [shift_apply_of_lt hmod h3, shift_apply_of_lt hr3.symm h3]
    · rw [shift_apply_of_ge hmod h3, shift_apply_of_ge hr3.symm h3]
  · rw [shift_apply_of_ge hr1.symm h1]
    have hmod : (((⟨(r1 - 28).toNat, by omega⟩ : Fin 28).val : ℤ) - b) % 56 = (r3 + 28) % 56 := by
      change (((r1 - 28).toNat : ℤ) - b) % 56 = (r3 + 28) % 56
      rw [Int.toNat_of_nonneg (by omega), hr1, hr3]
      have h1' : ((i.val : ℤ) - a) % 56 - 28 - b ≡ ((i.val : ℤ) - (a + b)) - 28 [ZMOD 56] := by
        have := ((Int.mod_modEq ((i.val : ℤ) - a) 56).sub_right 28).sub_right b
        simpa [sub_sub, add_comm, add_left_comm, add_assoc] using this
      have h2' : ((i.val : ℤ) - (a + b)) - 28 ≡ ((i.val : ℤ) - (a + b)) % 56 + 28 [ZMOD 56] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨1 - ((i.val : ℤ) - (a + b)) / 56, by omega⟩
      exact h1'.trans h2'
    by_cases h3 : r3 < 28
    · have hmod' : (((⟨(r1 - 28).toNat, by omega⟩ : Fin 28).val : ℤ) - b) % 56 = r3 + 28 := by
        rw [hmod]; exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [shift_apply_of_ge hmod' (by omega), shift_apply_of_lt hr3.symm h3, neg_neg]
      congr 1; ext; simp
    · have hmod' : (((⟨(r1 - 28).toNat, by omega⟩ : Fin 28).val : ℤ) - b) % 56 = r3 - 28 := by
        rw [hmod]
        have : (r3 + 28) % 56 = (r3 - 28 + 56) % 56 := by congr 1; ring
        rw [this, Int.add_emod_right]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [shift_apply_of_lt hmod' (by omega), shift_apply_of_ge hr3.symm h3]

lemma shift_mod56 (a b : ℤ) (h : a % 56 = b % 56) (v : S) : shift a v = shift b v := by
  ext i
  simp only [shift]
  have hm : ((i.val : ℤ) - a) % 56 = ((i.val : ℤ) - b) % 56 := by
    change (i.val : ℤ) - a ≡ (i.val : ℤ) - b [ZMOD 56]
    exact Int.ModEq.sub_left _ h
  simp only [hm]

lemma shift_28 (v : S) : shift 28 v = -v := by
  ext i
  simp only [shift, Pi.neg_apply]
  have hm : ((i.val : ℤ) - 28) % 56 = (i.val : ℤ) + 28 := by
    have : ((i.val : ℤ) - 28) % 56 = ((i.val : ℤ) + 28 - 56) % 56 := by congr 1; ring
    rw [this, Int.sub_emod_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hn : ¬ ((i.val : ℤ) + 28 < 28) := by omega
  simp only [hm, hn, ↓reduceDIte]
  congr 2; ext; simp

lemma shift_56 (v : S) : shift 56 v = v := by
  rw [show (56 : ℤ) = 28 + 28 by decide, ← shift_add, shift_28, shift_28, neg_neg]

lemma shift_mul56 (k m : ℤ) (v : S) : shift (k + 56 * m) v = shift k v :=
  shift_mod56 _ _ (by simp [Int.add_mul_emod_self_left]) v

lemma shift_sum (k : ℤ) {ι : Type*} (t : Finset ι) (f : ι → S) :
    shift k (∑ x ∈ t, f x) = ∑ x ∈ t, shift k (f x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [shift_zero_vec]
  | insert a s ha ih => simp [Finset.sum_insert ha, shift_add_vec, ih]

/-- Telescoping identity: for `k = 1` or `k = 3`, `w - shift k w = 2 • v`. -/
lemma two_smul_eq_sub_shift (k : ℤ) (hk : shift (28 * k) = fun v => -v) (v : S) :
    (∑ j : Fin 28, shift (j.val * k) v) - shift k (∑ j : Fin 28, shift (j.val * k) v) =
      (2 : ℤ) • v := by
  rw [shift_sum]
  have h1 : ∑ j : Fin 28, shift k (shift (j.val * k) v) =
      ∑ j : Fin 28, shift (((j.val : ℤ) + 1) * k) v := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [shift_add]; congr 1; ring
  rw [h1]
  have hs1 : ∑ j : Fin 28, shift ((j.val : ℤ) * k) v =
      v + ∑ j : Fin 27, shift (((j.val : ℤ) + 1) * k) v := by
    rw [Fin.sum_univ_succ]
    simp [shift_zero]
  have hs2 : ∑ j : Fin 28, shift (((j.val : ℤ) + 1) * k) v =
      (∑ j : Fin 27, shift (((j.val : ℤ) + 1) * k) v) + shift (28 * k) v := by
    rw [Fin.sum_univ_castSucc]
    simp
  rw [hs1, hs2, hk]
  ext i
  simp
  ring

/-!
## Modulo-7 reduction and the linear map `π : S →+ ZMod 7 × ZMod 7`
-/

def red7 (v : S) : S7 := fun i => (v i : ZMod 7)

lemma red7_add (u v : S) : red7 (u + v) = red7 u + red7 v := by
  ext i; simp [red7]

lemma red7_sub (u v : S) : red7 (u - v) = red7 u - red7 v := by
  ext i; simp [red7]

lemma red7_neg (v : S) : red7 (-v) = -red7 v := by
  ext i; simp [red7]

lemma red7_smul (c : ℤ) (v : S) : red7 (c • v) = (c : ZMod 7) • red7 v := by
  ext i; simp [red7]

lemma red7_shift (k : ℤ) (v : S) : red7 (shift k v) = shift7 k (red7 v) := by
  ext i
  simp only [red7, shift, shift7]
  split_ifs <;> simp

lemma shift7_zero (v : S7) : shift7 0 v = v := by
  ext i
  simp only [shift7, sub_zero]
  have hi : (i.val : ℤ) % 56 = i.val := Int.emod_eq_of_lt (by omega) (by omega)
  simp [hi, show (i.val : ℤ) < 28 by omega]

lemma shift7_add_vec (k : ℤ) (u v : S7) : shift7 k (u + v) = shift7 k u + shift7 k v := by
  ext i; simp only [shift7, Pi.add_apply]; split_ifs <;> ring

lemma shift7_sub_vec (k : ℤ) (u v : S7) : shift7 k (u - v) = shift7 k u - shift7 k v := by
  ext i; simp only [shift7, Pi.sub_apply]; split_ifs <;> ring

lemma shift7_zero_vec (k : ℤ) : shift7 k 0 = 0 := by
  ext i; simp [shift7]

lemma shift7_smul (k : ℤ) (c : ZMod 7) (v : S7) : shift7 k (c • v) = c • shift7 k v := by
  ext i; simp only [shift7, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

lemma shift7_sum (k : ℤ) {ι : Type*} (t : Finset ι) (f : ι → S7) :
    shift7 k (∑ x ∈ t, f x) = ∑ x ∈ t, shift7 k (f x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [shift7_zero_vec]
  | insert a s ha ih => simp [Finset.sum_insert ha, shift7_add_vec, ih]

lemma shift7_apply_of_lt {k : ℤ} {v : S7} {i : Fin 28} {r : ℤ}
    (hr : ((i.val : ℤ) - k) % 56 = r) (hlt : r < 28) :
    shift7 k v i = v ⟨r.toNat, by
      have := Int.emod_nonneg ((i.val : ℤ) - k) (by decide : (56 : ℤ) ≠ 0); omega⟩ := by
  simp only [shift7, hr, hlt, ↓reduceDIte]

lemma shift7_apply_of_ge {k : ℤ} {v : S7} {i : Fin 28} {r : ℤ}
    (hr : ((i.val : ℤ) - k) % 56 = r) (hge : ¬ (r < 28)) :
    shift7 k v i = -v ⟨(r - 28).toNat, by
      have := Int.emod_lt_of_pos ((i.val : ℤ) - k) (by decide : (0 : ℤ) < 56); omega⟩ := by
  simp only [shift7, hr, hge, ↓reduceDIte]

lemma shift7_add (a b : ℤ) (v : S7) : shift7 a (shift7 b v) = shift7 (a + b) v := by
  ext i
  set r1 : ℤ := ((i.val : ℤ) - a) % 56 with hr1
  set r3 : ℤ := ((i.val : ℤ) - (a + b)) % 56 with hr3
  have hr1_nn : 0 ≤ r1 := Int.emod_nonneg _ (by decide)
  have hr1_lt : r1 < 56 := Int.emod_lt_of_pos _ (by decide)
  have hr3_nn : 0 ≤ r3 := Int.emod_nonneg _ (by decide)
  have hr3_lt : r3 < 56 := Int.emod_lt_of_pos _ (by decide)
  by_cases h1 : r1 < 28
  · rw [shift7_apply_of_lt hr1.symm h1]
    have hmod : (((⟨r1.toNat, by omega⟩ : Fin 28).val : ℤ) - b) % 56 = r3 := by
      change ((r1.toNat : ℤ) - b) % 56 = r3
      rw [Int.toNat_of_nonneg hr1_nn, hr1, hr3]
      have h : ((i.val : ℤ) - a) % 56 - b ≡ ((i.val : ℤ) - a) - b [ZMOD 56] :=
        (Int.mod_modEq _ _).sub_right b
      rw [Int.ModEq, sub_sub] at h
      exact h
    by_cases h3 : r3 < 28
    · rw [shift7_apply_of_lt hmod h3, shift7_apply_of_lt hr3.symm h3]
    · rw [shift7_apply_of_ge hmod h3, shift7_apply_of_ge hr3.symm h3]
  · rw [shift7_apply_of_ge hr1.symm h1]
    have hmod : (((⟨(r1 - 28).toNat, by omega⟩ : Fin 28).val : ℤ) - b) % 56 = (r3 + 28) % 56 := by
      change (((r1 - 28).toNat : ℤ) - b) % 56 = (r3 + 28) % 56
      rw [Int.toNat_of_nonneg (by omega), hr1, hr3]
      have h1' : ((i.val : ℤ) - a) % 56 - 28 - b ≡ ((i.val : ℤ) - (a + b)) - 28 [ZMOD 56] := by
        have := ((Int.mod_modEq ((i.val : ℤ) - a) 56).sub_right 28).sub_right b
        simpa [sub_sub, add_comm, add_left_comm, add_assoc] using this
      have h2' : ((i.val : ℤ) - (a + b)) - 28 ≡ ((i.val : ℤ) - (a + b)) % 56 + 28 [ZMOD 56] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨1 - ((i.val : ℤ) - (a + b)) / 56, by omega⟩
      exact h1'.trans h2'
    by_cases h3 : r3 < 28
    · have hmod' : (((⟨(r1 - 28).toNat, by omega⟩ : Fin 28).val : ℤ) - b) % 56 = r3 + 28 := by
        rw [hmod]; exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [shift7_apply_of_ge hmod' (by omega), shift7_apply_of_lt hr3.symm h3, neg_neg]
      congr 1; ext; simp
    · have hmod' : (((⟨(r1 - 28).toNat, by omega⟩ : Fin 28).val : ℤ) - b) % 56 = r3 - 28 := by
        rw [hmod]
        have : (r3 + 28) % 56 = (r3 - 28 + 56) % 56 := by congr 1; ring
        rw [this, Int.add_emod_right]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [shift7_apply_of_lt hmod' (by omega), shift7_apply_of_ge hr3.symm h3]

/-- Companion matrix of `Q₁(x) = x^2 - 3x + 1` over `ZMod 7`. -/
def M : (ZMod 7 × ZMod 7) ≃+ (ZMod 7 × ZMod 7) where
  toFun p := (-p.2, p.1 + 3 * p.2)
  invFun p := (p.2 + 3 * p.1, -p.1)
  left_inv := fun ⟨a, b⟩ => by
    ext <;> dsimp only <;> ring
  right_inv := fun ⟨a, b⟩ => by
    ext <;> dsimp only <;> ring
  map_add' := fun ⟨a, b⟩ ⟨c, d⟩ => by
    ext <;> (simp only [Prod.fst_add, Prod.snd_add]; ring)

lemma M_smul (c : ZMod 7) (p : ZMod 7 × ZMod 7) : M (c • p) = c • M p := by
  rcases p with ⟨a, b⟩
  ext
  · simp [M]
  · simp [M]; ring

/-- Basis images `eVec k = M^k (1, 0)` for `k : Fin 28`. -/
def eVec (k : ℕ) : ZMod 7 × ZMod 7 := (M^[k]) (1, 0)

lemma eVec_succ (k : ℕ) : M (eVec k) = eVec (k + 1) := by
  simp [eVec, Function.iterate_succ_apply']

lemma M_pow_4 : ∀ p : ZMod 7 × ZMod 7, (M^[4]) p = -p := by decide

lemma M_pow_8 (p : ZMod 7 × ZMod 7) : (M^[8]) p = p := by
  rw [show (8 : ℕ) = 4 + 4 by rfl, Function.iterate_add_apply, M_pow_4, M_pow_4, neg_neg]

lemma M_pow_add_8 (k : ℕ) (p : ZMod 7 × ZMod 7) : (M^[k + 8]) p = (M^[k]) p := by
  rw [Function.iterate_add_apply, M_pow_8]

lemma M_pow_mod8 (n : ℕ) (p : ZMod 7 × ZMod 7) : (M^[n]) p = (M^[n % 8]) p := by
  have hq : ∀ q r : ℕ, (M^[r + 8 * q]) p = (M^[r]) p := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show r + 8 * (q + 1) = (r + 8 * q) + 8 by omega, M_pow_add_8, ih]
  have hdiv : n = n % 8 + 8 * (n / 8) := (Nat.mod_add_div n 8).symm
  conv_lhs => rw [hdiv]
  exact hq (n / 8) (n % 8)

lemma eVec_28 : eVec 28 = -eVec 0 := by
  change (M^[28]) (1, 0) = -(1, 0)
  rw [M_pow_mod8]
  exact M_pow_4 (1, 0)

/-- Evaluation map `π : S →+ ZMod 7 × ZMod 7` sending `x^k` to `M^k (1, 0)`. -/
def piHom : S →+ (ZMod 7 × ZMod 7) where
  toFun v := ∑ k : Fin 28, (v k : ZMod 7) • eVec k.val
  map_zero' := by simp
  map_add' u v := by
    simp only [Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib]

lemma piHom_shift_one (v : S) : piHom (shift 1 v) = M (piHom v) := by
  simp only [piHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, M_smul, eVec_succ]
  conv_lhs => rw [Fin.sum_univ_succ]
  conv_rhs => rw [Fin.sum_univ_castSucc]
  have h0 : shift 1 v 0 = -v ⟨27, by omega⟩ := by
    simp [shift]
  have hsucc : ∀ j : Fin 27, shift 1 v j.succ = v j.castSucc := fun j => by
    simp only [shift, Fin.val_succ]
    have hsub : ((j.val : ℤ) + 1 - 1) = (j.val : ℤ) := by ring
    have hm : (j.val : ℤ) % 56 = (j.val : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    have hmod : (((j.val + 1 : ℕ) : ℤ) - 1) % 56 = (j.val : ℤ) := by
      rw [Nat.cast_add, Nat.cast_one, hsub, hm]
    have hlt : (j.val : ℤ) < 28 := by omega
    simp only [hmod, hlt, ↓reduceDIte]
    rfl
  rw [h0]
  simp only [hsucc, Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
  rw [show (27 + 1 : ℕ) = 28 by rfl, eVec_28]
  simp [add_comm]

lemma piHom_shift_nat (n : ℕ) (v : S) : piHom (shift n v) = (M^[n]) (piHom v) := by
  induction n with
  | zero => simp [shift_zero]
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, add_comm, ← shift_add, piHom_shift_one, ih,
      Function.iterate_succ_apply']

lemma piHom_shift (k : ℤ) (v : S) : piHom (shift k v) = (M^[(k % 56).toNat]) (piHom v) := by
  have hnn : 0 ≤ k % 56 := Int.emod_nonneg k (by decide)
  have hmod : shift k v = shift ((k % 56).toNat : ℤ) v := by
    apply shift_mod56
    rw [Int.toNat_of_nonneg hnn, Int.emod_emod]
  rw [hmod, piHom_shift_nat]

/-- The `σ`-invariant sublattice `L := ker(π) ≤ S`. -/
def L : AddSubgroup S := piHom.ker

lemma mem_L_iff (v : S) : v ∈ L ↔ piHom v = 0 := Iff.rfl

lemma shift_mem_L (k : ℤ) {v : S} (hv : v ∈ L) : shift k v ∈ L := by
  rw [mem_L_iff] at hv ⊢
  rw [piHom_shift, hv]
  have h0 : ∀ n : ℕ, (M^[n]) (0 : ZMod 7 × ZMod 7) = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
  exact h0 _

/-- Restriction of `shift k` to the sublattice `L`. -/
def shiftL (k : ℤ) (v : L) : L := ⟨shift k v.1, shift_mem_L k v.2⟩

lemma shiftL_zero (v : L) : shiftL 0 v = v := Subtype.ext (shift_zero v.1)
lemma shiftL_add_vec (k : ℤ) (u v : L) : shiftL k (u + v) = shiftL k u + shiftL k v :=
  Subtype.ext (shift_add_vec k u.1 v.1)
lemma shiftL_neg_vec (k : ℤ) (v : L) : shiftL k (-v) = -shiftL k v :=
  Subtype.ext (shift_neg_vec k v.1)
lemma shiftL_add (a b : ℤ) (v : L) : shiftL a (shiftL b v) = shiftL (a + b) v :=
  Subtype.ext (shift_add a b v.1)
lemma shiftL_mul56 (k m : ℤ) (v : L) : shiftL (k + 56 * m) v = shiftL k v :=
  Subtype.ext (shift_mul56 k m v.1)
lemma shiftL_mod56 (a b : ℤ) (h : a % 56 = b % 56) (v : L) : shiftL a v = shiftL b v :=
  Subtype.ext (shift_mod56 a b h v.1)

/-!
## Semidirect products `Sdp r = L ⋊_{shiftL r} ℤ` for `r ∈ ℤ`
-/

/-- The semidirect product `L ⋊_{σ^r} ℤ`. -/
structure Sdp (r : ℤ) where
  vec : L
  exp : ℤ

lemma sdp_ext {r : ℤ} {a b : Sdp r} (hv : a.vec = b.vec) (he : a.exp = b.exp) : a = b := by
  cases a; cases b; cases hv; cases he; rfl

instance (r : ℤ) : Group (Sdp r) where
  mul g h := ⟨g.vec + shiftL (r * g.exp) h.vec, g.exp + h.exp⟩
  one := ⟨0, 0⟩
  inv g := ⟨-shiftL (-(r * g.exp)) g.vec, -g.exp⟩
  mul_assoc a b c := by
    apply sdp_ext
    · change (a.vec + shiftL (r * a.exp) b.vec) + shiftL (r * (a.exp + b.exp)) c.vec =
        a.vec + shiftL (r * a.exp) (b.vec + shiftL (r * b.exp) c.vec)
      rw [shiftL_add_vec, shiftL_add, add_assoc, show r * (a.exp + b.exp) = r * a.exp + r * b.exp by ring]
    · change (a.exp + b.exp) + c.exp = a.exp + (b.exp + c.exp)
      ring
  one_mul a := by
    apply sdp_ext
    · change 0 + shiftL (r * 0) a.vec = a.vec
      simp [shiftL_zero]
    · change 0 + a.exp = a.exp; simp
  mul_one a := by
    apply sdp_ext
    · change a.vec + shiftL (r * a.exp) 0 = a.vec
      exact Subtype.ext (by simp [shiftL, shift_zero_vec])
    · change a.exp + 0 = a.exp; simp
  inv_mul_cancel a := by
    apply sdp_ext
    · change -shiftL (-(r * a.exp)) a.vec + shiftL (r * -a.exp) a.vec = 0
      rw [show r * -a.exp = -(r * a.exp) by ring, neg_add_cancel]
    · change -a.exp + a.exp = 0; ring

lemma sdp_mul_vec {r : ℤ} (g h : Sdp r) :
    (g * h).vec = g.vec + shiftL (r * g.exp) h.vec := rfl

lemma sdp_mul_exp {r : ℤ} (g h : Sdp r) : (g * h).exp = g.exp + h.exp := rfl

lemma sdp_one_vec {r : ℤ} : (1 : Sdp r).vec = 0 := rfl

lemma sdp_one_exp {r : ℤ} : (1 : Sdp r).exp = 0 := rfl

lemma sdp_inv_vec {r : ℤ} (g : Sdp r) : (g⁻¹).vec = -shiftL (-(r * g.exp)) g.vec := rfl

lemma sdp_inv_exp {r : ℤ} (g : Sdp r) : (g⁻¹).exp = -g.exp := rfl

/-- Projection `Sdp r →* Multiplicative ℤ`. -/
def expHom (r : ℤ) : Sdp r →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd g.exp
  map_one' := rfl
  map_mul' _ _ := rfl

lemma sdp_npow_exp {r : ℤ} (g : Sdp r) (k : ℕ) : (g ^ k).exp = (k : ℤ) * g.exp := by
  induction k with
  | zero => simp [sdp_one_exp]
  | succ k ih =>
    rw [pow_succ, sdp_mul_exp, ih, Nat.cast_add, Nat.cast_one]
    ring

lemma sdp_zpow_exp {r : ℤ} (g : Sdp r) (k : ℤ) : (g ^ k).exp = k * g.exp := by
  have h := map_zpow (expHom r) g k
  change Multiplicative.ofAdd (g ^ k).exp = Multiplicative.ofAdd g.exp ^ k at h
  rw [← ofAdd_zsmul, zsmul_eq_mul] at h
  exact Multiplicative.ofAdd.injective h

lemma sdp_zero_exp_npow {r : ℤ} (a : L) (k : ℕ) :
    (⟨a, 0⟩ : Sdp r) ^ k = ⟨k • a, 0⟩ := by
  induction k with
  | zero => apply sdp_ext <;> simp [sdp_one_vec, sdp_one_exp]
  | succ k ih =>
    rw [pow_succ, ih]
    apply sdp_ext
    · simp [sdp_mul_vec, shiftL_zero, succ_nsmul]
    · simp [sdp_mul_exp]

lemma sdp_t_zpow (r : ℤ) (m : ℤ) : (⟨0, 1⟩ : Sdp r) ^ m = ⟨0, m⟩ := by
  have hnat : ∀ n : ℕ, (⟨0, 1⟩ : Sdp r) ^ n = ⟨0, n⟩ := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, ih]
      apply sdp_ext
      · exact Subtype.ext (by simp [sdp_mul_vec, shiftL, shift_zero_vec])
      · simp [sdp_mul_exp]
  cases m with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc, hnat]
    apply sdp_ext
    · exact Subtype.ext (by simp [sdp_inv_vec, shiftL, shift_zero_vec])
    · change -((n + 1 : ℕ) : ℤ) = Int.negSucc n; omega

/-- Every `Sdp r` is torsion-free. -/
lemma sdp_isTorsionFree (r : ℤ) : IsTorsionFree (Sdp r) := by
  intro g hg hfin
  rw [isOfFinOrder_iff_pow_eq_one] at hfin
  obtain ⟨k, hkpos, hgk⟩ := hfin
  have hexp : g.exp = 0 := by
    have h1 : (g ^ k).exp = 0 := by rw [hgk]; rfl
    rw [sdp_npow_exp] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast hkpos.ne')
  have hg_eq : g = ⟨g.vec, 0⟩ := sdp_ext rfl hexp
  rw [hg_eq, sdp_zero_exp_npow] at hgk
  have hvec : k • g.vec = 0 := congrArg Sdp.vec hgk
  have hvec0 : g.vec = 0 := by
    ext i
    have hi : ((k • g.vec).1 i) = 0 := congrArg (fun x : L => x.1 i) hvec
    simp only [AddSubgroup.coe_nsmul, Pi.smul_apply, nsmul_eq_mul] at hi
    exact (mul_eq_zero.mp hi).resolve_left (by exact_mod_cast hkpos.ne')
  exact hg (sdp_ext hvec0 hexp)

/-- Every `Sdp r` is virtually abelian (the subgroup with `56 ∣ exp` is abelian of finite index). -/
lemma sdp_isVirtuallyAbelian (r : ℤ) : IsVirtuallyAbelian (Sdp r) := by
  let mod56 : Sdp r →* Multiplicative (ZMod 56) :=
    { toFun := fun g => Multiplicative.ofAdd (g.exp : ZMod 56)
      map_one' := by simp [sdp_one_exp]
      map_mul' := fun g h => by simp [sdp_mul_exp, ofAdd_add] }
  refine ⟨mod56.ker, ?_, ?_⟩
  · have hfin : Finite (Sdp r ⧸ mod56.ker) :=
      Finite.of_injective _ (QuotientGroup.kerLift_injective mod56)
    exact Subgroup.finiteIndex_of_finite_quotient
  · intro a ha b hb
    have hda : (56 : ℤ) ∣ a.exp := by
      have h0 : (a.exp : ZMod 56) = 0 := Multiplicative.ofAdd.injective ha
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd a.exp 56).mp h0
    have hdb : (56 : ℤ) ∣ b.exp := by
      have h0 : (b.exp : ZMod 56) = 0 := Multiplicative.ofAdd.injective hb
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd b.exp 56).mp h0
    obtain ⟨ma, hma⟩ := hda
    obtain ⟨mb, hmb⟩ := hdb
    apply sdp_ext
    · change a.vec + shiftL (r * a.exp) b.vec = b.vec + shiftL (r * b.exp) a.vec
      have h1 : shiftL (r * a.exp) b.vec = b.vec := by
        rw [hma, show r * (56 * ma) = 0 + 56 * (r * ma) by ring, shiftL_mul56, shiftL_zero]
      have h2 : shiftL (r * b.exp) a.vec = a.vec := by
        rw [hmb, show r * (56 * mb) = 0 + 56 * (r * mb) by ring, shiftL_mul56, shiftL_zero]
      rw [h1, h2, add_comm]
    · change a.exp + b.exp = b.exp + a.exp
      ring

/-- Every `Sdp r` is finitely generated. -/
lemma sdp_fg (r : ℤ) : Group.FG (Sdp r) := by
  have hfgL : AddGroup.FG L := by
    let Lmod : Submodule ℤ S := L.toIntSubmodule
    have hfin : Module.Finite ℤ Lmod := Module.Finite.of_fg (IsNoetherian.noetherian Lmod)
    obtain ⟨s, hs⟩ := hfin.fg_top
    rw [AddGroup.fg_iff]
    let sL : Set L := (fun x : Lmod => (⟨x.1, x.2⟩ : L)) '' (s : Set Lmod)
    refine ⟨sL, ?_, (Set.toFinite _).image _⟩
    rw [eq_top_iff]
    intro x _
    have hx : (⟨x.1, x.2⟩ : Lmod) ∈ Submodule.span ℤ (s : Set Lmod) := by rw [hs]; trivial
    refine Submodule.span_induction
      (p := fun y _ => (⟨y.1, y.2⟩ : L) ∈ AddSubgroup.closure sL)
      (fun y hy => AddSubgroup.subset_closure ⟨y, hy, rfl⟩)
      (AddSubgroup.zero_mem _)
      (fun y z _ _ hy hz => AddSubgroup.add_mem _ hy hz)
      (fun c y _ hy => AddSubgroup.zsmul_mem _ hy c) hx
  rw [AddGroup.fg_iff] at hfgL
  obtain ⟨s, hsgen, hsfin⟩ := hfgL
  rw [Group.fg_iff]
  let T : Set (Sdp r) := insert (⟨0, 1⟩ : Sdp r) ((fun a => (⟨a, 0⟩ : Sdp r)) '' s)
  refine ⟨T, ?_, (hsfin.image _).insert _⟩
  rw [eq_top_iff]
  intro g _
  have hfac : g = (⟨g.vec, 0⟩ : Sdp r) * (⟨0, 1⟩ : Sdp r) ^ g.exp := by
    rw [sdp_t_zpow]
    apply sdp_ext
    · exact Subtype.ext (by simp [sdp_mul_vec, shiftL, shift_zero_vec])
    · simp [sdp_mul_exp]
  rw [hfac]
  refine Subgroup.mul_mem _ ?_ (Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)) _)
  have hmem : g.vec ∈ AddSubgroup.closure s := by rw [hsgen]; trivial
  refine AddSubgroup.closure_induction
    (p := fun a _ => (⟨a, 0⟩ : Sdp r) ∈ Subgroup.closure T)
    (fun a ha => Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ ha)))
    (Subgroup.one_mem _)
    (fun a b _ _ ha hb => by
      have hmul : (⟨a + b, 0⟩ : Sdp r) = ⟨a, 0⟩ * ⟨b, 0⟩ := by
        apply sdp_ext <;> simp [sdp_mul_vec, sdp_mul_exp, shiftL_zero]
      rw [hmul]; exact Subgroup.mul_mem _ ha hb)
    (fun a _ ha => by
      have hinv : (⟨-a, 0⟩ : Sdp r) = (⟨a, 0⟩ : Sdp r)⁻¹ := by
        apply sdp_ext <;> simp [sdp_inv_vec, sdp_inv_exp, shiftL_zero]
      rw [hinv]; exact Subgroup.inv_mem _ ha)
    hmem

/-!
## Explicit isomorphism `Sdp 1 × ℤ ≅ Sdp 3 × ℤ`
-/

/-- Explicit isomorphism `Sdp 3 × Multiplicative ℤ ≃* Sdp 1 × Multiplicative ℤ` using
`3 * 19 - 56 * 1 = 1`. -/
def isoProdZ : Sdp 3 × Multiplicative ℤ ≃* Sdp 1 × Multiplicative ℤ where
  toFun p :=
    (⟨p.1.vec, 3 * p.1.exp + 56 * p.2.toAdd⟩, Multiplicative.ofAdd (p.1.exp + 19 * p.2.toAdd))
  invFun q :=
    (⟨q.1.vec, 19 * q.1.exp - 56 * q.2.toAdd⟩, Multiplicative.ofAdd (-q.1.exp + 3 * q.2.toAdd))
  left_inv := fun ⟨⟨a, u⟩, z⟩ => by
    apply Prod.ext
    · apply sdp_ext
      · rfl
      · change 19 * (3 * u + 56 * z.toAdd) - 56 * (u + 19 * z.toAdd) = u; ring
    · apply Multiplicative.toAdd.injective
      change -(3 * u + 56 * z.toAdd) + 3 * (u + 19 * z.toAdd) = z.toAdd; ring
  right_inv := fun ⟨⟨a, x⟩, y⟩ => by
    apply Prod.ext
    · apply sdp_ext
      · rfl
      · change 3 * (19 * x - 56 * y.toAdd) + 56 * (-x + 3 * y.toAdd) = x; ring
    · apply Multiplicative.toAdd.injective
      change (19 * x - 56 * y.toAdd) + 19 * (-x + 3 * y.toAdd) = y.toAdd; ring
  map_mul' := fun ⟨⟨a1, u1⟩, z1⟩ ⟨⟨a2, u2⟩, z2⟩ => by
    apply Prod.ext
    · apply sdp_ext
      · change a1 + shiftL (3 * u1) a2 = a1 + shiftL (1 * (3 * u1 + 56 * z1.toAdd)) a2
        rw [one_mul, shiftL_mul56]
      · change 3 * (u1 + u2) + 56 * (z1.toAdd + z2.toAdd) =
          (3 * u1 + 56 * z1.toAdd) + (3 * u2 + 56 * z2.toAdd)
        ring
    · apply Multiplicative.toAdd.injective
      change (u1 + u2) + 19 * (z1.toAdd + z2.toAdd) =
        (u1 + 19 * z1.toAdd) + (u2 + 19 * z2.toAdd)
      ring

/-!
## Non-isomorphism `Sdp 1 ≇ Sdp 3`
-/

/-- Characterization of `g.exp = 0` via the commutator subgroup for `r = 1` or `r = 3`. -/
lemma exp_eq_zero_iff_sq_mem_commutator (r : ℤ) (hr : shift (28 * r) = fun v => -v)
    (g : Sdp r) : g.exp = 0 ↔ g ^ 2 ∈ commutator (Sdp r) := by
  constructor
  · intro hg
    have hg_eq : g = ⟨g.vec, 0⟩ := sdp_ext rfl hg
    rw [hg_eq, sdp_zero_exp_npow]
    let w : L := ∑ j : Fin 28, shiftL ((j.val : ℤ) * r) g.vec
    have hw : w - shiftL r w = (2 : ℤ) • g.vec := by
      apply Subtype.ext
      have hval : w.1 = ∑ j : Fin 28, shift ((j.val : ℤ) * r) g.vec.1 := by
        simp [w, shiftL]
      change w.1 - shift r w.1 = (2 : ℤ) • g.vec.1
      rw [hval]
      exact two_smul_eq_sub_shift r hr g.vec.1
    have hcomm : ⁅(⟨w, 0⟩ : Sdp r), (⟨0, 1⟩ : Sdp r)⁆ = ⟨(2 : ℕ) • g.vec, 0⟩ := by
      rw [commutatorElement_def]
      apply sdp_ext
      · change ((w + shiftL (r * 0) 0) + shiftL (r * (0 + 1)) (-shiftL (-(r * 0)) w)) +
            shiftL (r * ((0 + 1) + -0)) (-shiftL (-(r * 1)) 0) = (2 : ℕ) • g.vec
        have h0 : ∀ k : ℤ, shiftL k (0 : L) = 0 := fun k => Subtype.ext (shift_zero_vec k)
        simp only [h0, neg_zero, add_zero, zero_add, mul_zero, shiftL_zero, mul_one,
          shiftL_neg_vec]
        rw [← sub_eq_add_neg, hw]
        rfl
      · change ((0 + 1) + -0) + -1 = 0; ring
    rw [← hcomm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  · intro hmem
    have hle : commutator (Sdp r) ≤ (expHom r).ker :=
      (Abelianization.commutator_subset_ker (expHom r))
    have hker : g ^ 2 ∈ (expHom r).ker := hle hmem
    have h0 : (g ^ 2).exp = 0 := Multiplicative.ofAdd.injective hker
    rw [sdp_npow_exp] at h0
    omega

/-- Predicate: `a ∈ 7 L`. -/
def MemSevenL (a : L) : Prop := ∃ b : L, a = (7 : ℤ) • b

/-- `Q₁(σ^k)(a) := σ^(2k)(a) - 3 σ^k(a) + a` on `L`. -/
def Q1L (k : ℤ) (a : L) : L := shiftL (2 * k) a - (3 : ℤ) • shiftL k a + a

/-- An explicit element `u2 ∈ L` whose `Q₁(σ)`-image lies in `7 L`. -/
def u2Val : S := fun i =>
  let sgn : ℤ := if (i.val / 4) % 2 = 0 then 1 else -1
  match i.val % 4 with
  | 0 => sgn
  | 1 => 3 * sgn
  | 2 => sgn
  | _ => 0

def rVal : S := fun i =>
  let sgn : ℤ := if (i.val / 4) % 2 = 0 then 1 else -1
  if i.val % 4 = 2 then -sgn else 0

lemma u2Val_mem_L : u2Val ∈ L := by
  rw [mem_L_iff]; decide

lemma rVal_mem_L : rVal ∈ L := by
  rw [mem_L_iff]; decide

lemma Q1_u2Val : shift 2 u2Val - (3 : ℤ) • shift 1 u2Val + u2Val = (7 : ℤ) • rVal := by
  decide

def u0 : L := ⟨(7 : ℤ) • Pi.single 0 1, by
  rw [mem_L_iff]; decide⟩

def u1 : L := ⟨(7 : ℤ) • Pi.single 1 1, by
  rw [mem_L_iff]; decide⟩

def u2 : L := ⟨u2Val, u2Val_mem_L⟩

def u3 : L := shiftL 1 u2

lemma Q1L_u0 : MemSevenL (Q1L 1 u0) := by
  refine ⟨⟨shift 2 (Pi.single 0 1) - (3 : ℤ) • shift 1 (Pi.single 0 1) + Pi.single 0 1, ?_⟩, ?_⟩
  · rw [mem_L_iff]; decide
  · apply Subtype.ext
    change shift 2 ((7 : ℤ) • Pi.single 0 1) - (3 : ℤ) • shift 1 ((7 : ℤ) • Pi.single 0 1) +
        (7 : ℤ) • Pi.single 0 1 =
      (7 : ℤ) • (shift 2 (Pi.single 0 1) - (3 : ℤ) • shift 1 (Pi.single 0 1) + Pi.single 0 1)
    rw [shift_smul, shift_smul]
    ext i; simp; ring

lemma Q1L_u1 : MemSevenL (Q1L 1 u1) := by
  refine ⟨⟨shift 2 (Pi.single 1 1) - (3 : ℤ) • shift 1 (Pi.single 1 1) + Pi.single 1 1, ?_⟩, ?_⟩
  · rw [mem_L_iff]; decide
  · apply Subtype.ext
    change shift 2 ((7 : ℤ) • Pi.single 1 1) - (3 : ℤ) • shift 1 ((7 : ℤ) • Pi.single 1 1) +
        (7 : ℤ) • Pi.single 1 1 =
      (7 : ℤ) • (shift 2 (Pi.single 1 1) - (3 : ℤ) • shift 1 (Pi.single 1 1) + Pi.single 1 1)
    rw [shift_smul, shift_smul]
    ext i; simp; ring

lemma Q1L_u2 : MemSevenL (Q1L 1 u2) := by
  refine ⟨⟨rVal, rVal_mem_L⟩, ?_⟩
  apply Subtype.ext
  exact Q1_u2Val

lemma Q1L_shiftL_comm (k m : ℤ) (a : L) : Q1L k (shiftL m a) = shiftL m (Q1L k a) := by
  apply Subtype.ext
  change shift (2 * k) (shift m a.1) - (3 : ℤ) • shift k (shift m a.1) + shift m a.1 =
    shift m (shift (2 * k) a.1 - (3 : ℤ) • shift k a.1 + a.1)
  rw [shift_add, shift_add, shift_add_vec, show shift (2 * k) a.1 - (3 : ℤ) • shift k a.1 =
      shift (2 * k) a.1 + -((3 : ℤ) • shift k a.1) by ring,
    shift_add_vec, shift_neg_vec, shift_smul, shift_add, shift_add]
  rw [add_comm (2 * k) m, add_comm k m]
  abel

lemma Q1L_u3 : MemSevenL (Q1L 1 u3) := by
  obtain ⟨b, hb⟩ := Q1L_u2
  refine ⟨shiftL 1 b, ?_⟩
  rw [u3, Q1L_shiftL_comm, hb]
  exact Subtype.ext (shift_smul 1 7 b.1)

lemma Q1L_add (k : ℤ) (a b : L) : Q1L k (a + b) = Q1L k a + Q1L k b := by
  apply Subtype.ext
  change shift (2 * k) (a.1 + b.1) - (3 : ℤ) • shift k (a.1 + b.1) + (a.1 + b.1) =
    (shift (2 * k) a.1 - (3 : ℤ) • shift k a.1 + a.1) +
    (shift (2 * k) b.1 - (3 : ℤ) • shift k b.1 + b.1)
  rw [shift_add_vec, shift_add_vec]
  ext i; simp; ring

lemma Q1L_zsmul (k c : ℤ) (a : L) : Q1L k (c • a) = c • Q1L k a := by
  apply Subtype.ext
  change shift (2 * k) (c • a.1) - (3 : ℤ) • shift k (c • a.1) + c • a.1 =
    c • (shift (2 * k) a.1 - (3 : ℤ) • shift k a.1 + a.1)
  rw [shift_smul, shift_smul]
  ext i; simp; ring

lemma memSevenL_add {a b : L} (ha : MemSevenL a) (hb : MemSevenL b) : MemSevenL (a + b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x + y, by rw [smul_add]⟩

lemma memSevenL_sub {a b : L} (ha : MemSevenL a) (hb : MemSevenL b) : MemSevenL (a - b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x - y, by rw [smul_sub]⟩

lemma memSevenL_zsmul (c : ℤ) {a : L} (ha : MemSevenL a) : MemSevenL (c • a) := by
  obtain ⟨x, rfl⟩ := ha
  exact ⟨c • x, by rw [smul_comm]⟩

/-- The `7^4 = 2401` elements of `L` in `ker(Q₁(σ) mod 7L)`. -/
def combo (q : Fin 7 × Fin 7 × Fin 7 × Fin 7) : L :=
  (q.1.val : ℤ) • u0 + (q.2.1.val : ℤ) • u1 + (q.2.2.1.val : ℤ) • u2 + (q.2.2.2.val : ℤ) • u3

lemma Q1L_combo (q : Fin 7 × Fin 7 × Fin 7 × Fin 7) : MemSevenL (Q1L 1 (combo q)) := by
  simp only [combo, Q1L_add, Q1L_zsmul]
  exact memSevenL_add
    (memSevenL_add
      (memSevenL_add (memSevenL_zsmul _ Q1L_u0) (memSevenL_zsmul _ Q1L_u1))
      (memSevenL_zsmul _ Q1L_u2))
    (memSevenL_zsmul _ Q1L_u3)

lemma combo_sub_not_memSevenL {p q : Fin 7 × Fin 7 × Fin 7 × Fin 7} (hne : p ≠ q) :
    ¬ MemSevenL (combo p - combo q) := by
  intro ⟨b, hb⟩
  have hval : (combo p - combo q).1 = (7 : ℤ) • b.1 := congrArg Subtype.val hb
  have hu2_0 : u2.1 0 = 1 := by decide
  have hu2_1 : u2.1 1 = 3 := by decide
  have hu3_0 : u3.1 0 = 0 := by decide
  have hu3_1 : u3.1 1 = 1 := by decide
  have hu0_0 : u0.1 0 = 7 := by decide
  have hu0_1 : u0.1 1 = 0 := by decide
  have hu1_0 : u1.1 0 = 0 := by decide
  have hu1_1 : u1.1 1 = 7 := by decide
  have h0 := congrFun hval 0
  have h1 := congrFun hval 1
  simp only [AddSubgroup.coe_sub, combo, AddSubgroup.coe_add, AddSubgroup.coe_zsmul,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hu0_0, hu0_1, hu1_0, hu1_1, hu2_0, hu2_1, hu3_0, hu3_1] at h0 h1
  have hc : p.2.2.1 = q.2.2.1 := by
    ext; have hp := p.2.2.1.isLt; have hq := q.2.2.1.isLt; omega
  have hd : p.2.2.2 = q.2.2.2 := by
    ext; have hp := p.2.2.2.isLt; have hq := q.2.2.2.isLt
    have hcv : p.2.2.1.val = q.2.2.1.val := congrArg Fin.val hc
    omega
  -- Now `combo p - combo q = 7 • ((a1 - a2) • e_0 + (b1 - b2) • e_1)`
  have h7eq : (7 : ℤ) • (((p.1.val : ℤ) - q.1.val) • Pi.single (0 : Fin 28) (1 : ℤ) +
      ((p.2.1.val : ℤ) - q.2.1.val) • Pi.single (1 : Fin 28) (1 : ℤ)) = (7 : ℤ) • b.1 := by
    rw [← hval]
    have hcv : p.2.2.1 = q.2.2.1 := hc
    have hdv : p.2.2.2 = q.2.2.2 := hd
    ext i
    simp only [AddSubgroup.coe_sub, combo, hcv, hdv, AddSubgroup.coe_add, AddSubgroup.coe_zsmul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u0, u1]
    ring
  have hb_eq : b.1 = ((p.1.val : ℤ) - q.1.val) • Pi.single (0 : Fin 28) (1 : ℤ) +
      ((p.2.1.val : ℤ) - q.2.1.val) • Pi.single (1 : Fin 28) (1 : ℤ) := by
    ext i
    have hi := congrFun h7eq i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    omega
  have hpi : piHom b.1 = 0 := b.2
  rw [hb_eq, map_add] at hpi
  have hpi0 : piHom (Pi.single (0 : Fin 28) (1 : ℤ)) = (1, 0) := by decide
  have hpi1 : piHom (Pi.single (1 : Fin 28) (1 : ℤ)) = (0, 1) := by decide
  rw [map_zsmul, map_zsmul, hpi0, hpi1] at hpi
  have ha0 : (((p.1.val : ℤ) - q.1.val : ℤ) : ZMod 7) = 0 := by
    have := congrArg Prod.fst hpi
    rw [Int.cast_sub]
    simpa using this
  have hb0 : (((p.2.1.val : ℤ) - q.2.1.val : ℤ) : ZMod 7) = 0 := by
    have := congrArg Prod.snd hpi
    rw [Int.cast_sub]
    simpa using this
  have hda : (7 : ℤ) ∣ (p.1.val : ℤ) - q.1.val :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp ha0
  have hdb : (7 : ℤ) ∣ (p.2.1.val : ℤ) - q.2.1.val :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hb0
  have ha : p.1 = q.1 := by
    ext; have hp := p.1.isLt; have hq := q.1.isLt; obtain ⟨t, ht⟩ := hda; omega
  have hb' : p.2.1 = q.2.1 := by
    ext; have hp := p.2.1.isLt; have hq := q.2.1.isLt; obtain ⟨t, ht⟩ := hdb; omega
  apply hne
  rcases p with ⟨p1, p2, p3, p4⟩
  rcases q with ⟨q1, q2, q3, q4⟩
  simp only at ha hb' hc hd
  subst ha hb' hc hd
  rfl

/-- Explicit inverse polynomial `W(x)` over `𝔽_7` satisfying `W(x) * Q₁(x^3) = Q₂(x)` in
`𝔽_7[x]/(x^28 + 1)`. -/
def wCoeff : Fin 28 → ZMod 7 :=
  ![0, 1, 5, 1, 1, 2, 3, 2, 1, 1, 5, 1, 0, 6, 2, 6, 6, 5, 4, 5, 6, 6, 2, 6, 0, 1, 5, 1]

def Q1_3_7 (v : S7) : S7 := shift7 6 v - (3 : ZMod 7) • shift7 3 v + v
def Q2_1_7 (v : S7) : S7 := shift7 2 v + (3 : ZMod 7) • shift7 1 v + v
def WOp (v : S7) : S7 := ∑ j : Fin 28, wCoeff j • shift7 (j.val : ℤ) v

lemma WOp_add (u v : S7) : WOp (u + v) = WOp u + WOp v := by
  simp only [WOp, shift7_add_vec, smul_add, Finset.sum_add_distrib]

lemma WOp_smul (c : ZMod 7) (v : S7) : WOp (c • v) = c • WOp v := by
  simp only [WOp, shift7_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => smul_comm _ _ _

lemma WOp_sum {ι : Type*} (t : Finset ι) (f : ι → S7) :
    WOp (∑ x ∈ t, f x) = ∑ x ∈ t, WOp (f x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [WOp, shift7_zero_vec]
  | insert a s ha ih => simp [Finset.sum_insert ha, WOp_add, ih]

lemma Q1_3_7_add (u v : S7) : Q1_3_7 (u + v) = Q1_3_7 u + Q1_3_7 v := by
  simp only [Q1_3_7, shift7_add_vec, smul_add]; abel

lemma Q1_3_7_smul (c : ZMod 7) (v : S7) : Q1_3_7 (c • v) = c • Q1_3_7 v := by
  simp only [Q1_3_7, shift7_smul, smul_add, smul_sub, smul_comm c (3 : ZMod 7)]

lemma Q1_3_7_sum {ι : Type*} (t : Finset ι) (f : ι → S7) :
    Q1_3_7 (∑ x ∈ t, f x) = ∑ x ∈ t, Q1_3_7 (f x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Q1_3_7, shift7_zero_vec]
  | insert a s ha ih => simp [Finset.sum_insert ha, Q1_3_7_add, ih]

lemma Q2_1_7_add (u v : S7) : Q2_1_7 (u + v) = Q2_1_7 u + Q2_1_7 v := by
  simp only [Q2_1_7, shift7_add_vec, smul_add]; abel

lemma Q2_1_7_smul (c : ZMod 7) (v : S7) : Q2_1_7 (c • v) = c • Q2_1_7 v := by
  simp only [Q2_1_7, shift7_smul, smul_add, smul_comm c (3 : ZMod 7)]

lemma Q2_1_7_sum {ι : Type*} (t : Finset ι) (f : ι → S7) :
    Q2_1_7 (∑ x ∈ t, f x) = ∑ x ∈ t, Q2_1_7 (f x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Q2_1_7, shift7_zero_vec]
  | insert a s ha ih => simp [Finset.sum_insert ha, Q2_1_7_add, ih]

lemma WOp_shift7 (k : ℤ) (v : S7) : WOp (shift7 k v) = shift7 k (WOp v) := by
  simp only [WOp, shift7_sum, shift7_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [shift7_add, shift7_add, add_comm]

lemma Q1_3_7_shift7 (k : ℤ) (v : S7) : Q1_3_7 (shift7 k v) = shift7 k (Q1_3_7 v) := by
  simp only [Q1_3_7, shift7_add_vec, shift7_sub_vec, shift7_smul, shift7_add]
  rw [add_comm (6 : ℤ) k, add_comm (3 : ℤ) k]

lemma Q2_1_7_shift7 (k : ℤ) (v : S7) : Q2_1_7 (shift7 k v) = shift7 k (Q2_1_7 v) := by
  simp only [Q2_1_7, shift7_add_vec, shift7_smul, shift7_add]
  rw [add_comm (2 : ℤ) k, add_comm (1 : ℤ) k]

lemma WOp_Q1_3_basis : WOp (Q1_3_7 (Pi.single 0 1)) = Q2_1_7 (Pi.single 0 1) := by
  decide

lemma shift7_single_zero (k : Fin 28) : shift7 (k.val : ℤ) (Pi.single 0 1) = Pi.single k 1 := by
  ext i
  simp only [shift7, Pi.single_apply]
  by_cases hik : i = k
  · subst hik
    simp
  · have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
    by_cases hlt : k.val < i.val
    · have hm : ((i.val : ℤ) - k.val) % 56 = (i.val : ℤ) - k.val :=
        Int.emod_eq_of_lt (by omega) (by omega)
      have h28 : (i.val : ℤ) - k.val < 28 := by omega
      have hnz : (⟨((i.val : ℤ) - k.val).toNat, by omega⟩ : Fin 28) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp only [hm, h28, ↓reduceDIte, hnz, ↓reduceIte, hik]
    · have hm : ((i.val : ℤ) - k.val) % 56 = (i.val : ℤ) - k.val + 56 := by
        have : ((i.val : ℤ) - k.val) % 56 = ((i.val : ℤ) - k.val + 56) % 56 := by
          rw [Int.add_emod_right]
        rw [this]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have h28 : ¬ ((i.val : ℤ) - k.val + 56 < 28) := by omega
      have hnz : (⟨((i.val : ℤ) - k.val + 56 - 28).toNat, by omega⟩ : Fin 28) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp only [hm, h28, ↓reduceDIte, hnz, ↓reduceIte, hik, neg_zero]

lemma WOp_Q1_3_eq_Q2_1 (v : S7) : WOp (Q1_3_7 v) = Q2_1_7 v := by
  have hdec : v = ∑ k : Fin 28, v k • shift7 (k.val : ℤ) (Pi.single 0 1) := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, shift7_single_zero, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  conv_lhs => rw [hdec]
  conv_rhs => rw [hdec]
  rw [Q1_3_7_sum, WOp_sum, Q2_1_7_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Q1_3_7_smul, WOp_smul, Q2_1_7_smul, Q1_3_7_shift7, WOp_shift7, Q2_1_7_shift7,
    WOp_Q1_3_basis]

/-- If `Q₂(σ̄)(v) = 0` and `v 0 = 0`, `v 1 = 0`, then `v = 0`. -/
lemma eq_zero_of_Q2_1_7_eq_zero {v : S7} (hq : Q2_1_7 v = 0) (h0 : v 0 = 0) (h1 : v 1 = 0) :
    v = 0 := by
  have hrec : ∀ k : ℕ, (hk : k < 28) → v ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      match k with
      | 0 => exact h0
      | 1 => exact h1
      | n + 2 =>
        have hn2 : n + 2 < 28 := hk
        have hstep := congrFun hq ⟨n + 2, hn2⟩
        simp only [Q2_1_7, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, shift7] at hstep
        have hm2 : (((n + 2 : ℕ) : ℤ) - 2) % 56 = (n : ℤ) := by
          rw [show ((n + 2 : ℕ) : ℤ) - 2 = (n : ℤ) by omega]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        have hm1 : (((n + 2 : ℕ) : ℤ) - 1) % 56 = ((n + 1 : ℕ) : ℤ) := by
          rw [show ((n + 2 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) by omega]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        have hlt2 : (n : ℤ) < 28 := by omega
        have hlt1 : ((n + 1 : ℕ) : ℤ) < 28 := by omega
        simp only [hm2, hlt2, hm1, hlt1, ↓reduceDIte] at hstep
        have hv0 : v ⟨(n : ℤ).toNat, by omega⟩ = 0 := by
          simpa using ih n (by omega) (by omega)
        have hv1 : v ⟨((n + 1 : ℕ) : ℤ).toNat, by omega⟩ = 0 := by
          simpa using ih (n + 1) (by omega) (by omega)
        rw [hv0, hv1] at hstep
        simpa using hstep
  ext i
  exact hrec i.val i.isLt

lemma Q1_M_3_inj : ∀ p : ZMod 7 × ZMod 7,
    (M^[6]) p - (3 : ZMod 7) • (M^[3]) p + p = 0 → p = 0 := by decide

lemma Q1_M_neg3_inj : ∀ p : ZMod 7 × ZMod 7,
    (M^[2]) p - (3 : ZMod 7) • (M^[5]) p + p = 0 → p = 0 := by decide

lemma three_zsmul_eq (p : ZMod 7 × ZMod 7) : (3 : ℤ) • p = (3 : ZMod 7) • p := by
  rcases p with ⟨a, b⟩
  ext <;> simp [zsmul_eq_mul]

/-- Key upper bound: any `u ∈ L` with `Q₁(σ^(±3))(u) ∈ 7 L` and `u 0 ≡ u 1 ≡ 0 (mod 7)` lies
in `7 L`. -/
lemma memSevenL_of_Q1L_three (ε : ℤ) (hε : ε = 1 ∨ ε = -1) {u : L}
    (hq : MemSevenL (Q1L (3 * ε) u)) (h0 : (u.1 0 : ZMod 7) = 0) (h1 : (u.1 1 : ZMod 7) = 0) :
    MemSevenL u := by
  obtain ⟨b, hb⟩ := hq
  -- Step 1: reduce mod 7 to get `Q₁_3_7 (red7 u.1) = 0`.
  have hq7_eps : shift7 (2 * (3 * ε)) (red7 u.1) - (3 : ZMod 7) • shift7 (3 * ε) (red7 u.1) +
      red7 u.1 = 0 := by
    have hval : (Q1L (3 * ε) u).1 = (7 : ℤ) • b.1 := congrArg Subtype.val hb
    have hred := congrArg red7 hval
    change red7 (shift (2 * (3 * ε)) u.1 - (3 : ℤ) • shift (3 * ε) u.1 + u.1) =
      red7 ((7 : ℤ) • b.1) at hred
    rw [red7_add, red7_sub, red7_smul, red7_shift, red7_shift, red7_smul] at hred
    have h7 : ((7 : ℤ) : ZMod 7) = 0 := by decide
    have h3 : ((3 : ℤ) : ZMod 7) = 3 := by decide
    rw [h7, zero_smul, h3] at hred
    exact hred
  have hq7 : Q1_3_7 (red7 u.1) = 0 := by
    rcases hε with rfl | rfl
    · simpa [Q1_3_7] using hq7_eps
    · have hsh := congrArg (shift7 6) hq7_eps
      rw [shift7_zero_vec, shift7_add_vec, shift7_sub_vec, shift7_smul, shift7_add, shift7_add]
        at hsh
      have h6a : (6 : ℤ) + 2 * (3 * -1) = 0 := by ring
      have h6b : (6 : ℤ) + 3 * -1 = 3 := by ring
      rw [h6a, h6b, shift7_zero] at hsh
      change shift7 6 (red7 u.1) - (3 : ZMod 7) • shift7 3 (red7 u.1) + red7 u.1 = 0
      rw [← hsh]
      abel
  -- Step 2: apply `WOp` to obtain `Q2_1_7 (red7 u.1) = 0`, hence `red7 u.1 = 0`.
  have hq2 : Q2_1_7 (red7 u.1) = 0 := by
    rw [← WOp_Q1_3_eq_Q2_1, hq7]
    simp [WOp, shift7_zero_vec]
  have hred0 : red7 u.1 = 0 := eq_zero_of_Q2_1_7_eq_zero hq2 h0 h1
  -- Step 3: write `u.1 = 7 • z` for `z : S` and show `z ∈ L`.
  have hdvd : ∀ i : Fin 28, (7 : ℤ) ∣ u.1 i := fun i =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd (u.1 i) 7).mp (congrFun hred0 i)
  let z : S := fun i => u.1 i / 7
  have huz : u.1 = (7 : ℤ) • z := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, z]
    exact (Int.mul_ediv_cancel' (hdvd i)).symm
  have hzb : shift (2 * (3 * ε)) z - (3 : ℤ) • shift (3 * ε) z + z = b.1 := by
    have hval : shift (2 * (3 * ε)) u.1 - (3 : ℤ) • shift (3 * ε) u.1 + u.1 = (7 : ℤ) • b.1 :=
      congrArg Subtype.val hb
    rw [huz, shift_smul, shift_smul] at hval
    ext i
    have hi := congrFun hval i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    omega
  have hpiz : piHom z = 0 := by
    have hpib : piHom (shift (2 * (3 * ε)) z - (3 : ℤ) • shift (3 * ε) z + z) = 0 := by
      rw [hzb]; exact b.2
    rw [map_add, map_sub, map_zsmul, piHom_shift, piHom_shift, three_zsmul_eq] at hpib
    rcases hε with rfl | rfl
    · have hm1 : ((2 * (3 * (1 : ℤ))) % 56).toNat = 6 := by decide
      have hm2 : ((3 * (1 : ℤ)) % 56).toNat = 3 := by decide
      rw [hm1, hm2] at hpib
      exact Q1_M_3_inj (piHom z) hpib
    · have hm1 : ((2 * (3 * (-1 : ℤ))) % 56).toNat = 50 := by decide
      have hm2 : ((3 * (-1 : ℤ)) % 56).toNat = 53 := by decide
      rw [hm1, hm2, M_pow_mod8 50, M_pow_mod8 53] at hpib
      exact Q1_M_neg3_inj (piHom z) hpib
  exact ⟨⟨z, hpiz⟩, Subtype.ext huz⟩

/-- No group isomorphism `Sdp 1 ≃* Sdp 3` exists. -/
lemma not_iso : IsEmpty (Sdp 1 ≃* Sdp 3) := by
  refine ⟨fun f => ?_⟩
  have hr1 : shift (28 * 1) = fun v => -v := by funext v; simpa using shift_28 v
  have hr3 : shift (28 * 3) = fun v => -v := by
    funext v
    rw [show (28 * 3 : ℤ) = 28 + 56 * 1 by ring, shift_mul56, shift_28]
  -- `f` preserves `{g | g.exp = 0}`
  have hf_zero : ∀ g : Sdp 1, g.exp = 0 ↔ (f g).exp = 0 := fun g => by
    rw [exp_eq_zero_iff_sq_mem_commutator 1 hr1, exp_eq_zero_iff_sq_mem_commutator 3 hr3]
    constructor
    · intro h
      have hmap : f (g ^ 2) ∈ Subgroup.map f.toMonoidHom (commutator (Sdp 1)) :=
        ⟨g ^ 2, h, rfl⟩
      rw [map_pow] at hmap
      have hle : Subgroup.map f.toMonoidHom (commutator (Sdp 1)) ≤ commutator (Sdp 3) := by
        rw [Subgroup.map_le_iff_le_comap, commutator_eq_closure, Subgroup.closure_le]
        rintro _ ⟨x, y, rfl⟩
        change f ⁅x, y⁆ ∈ commutator (Sdp 3)
        rw [map_commutatorElement]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      exact hle hmap
    · intro h
      have hmap : f.symm ((f g) ^ 2) ∈ Subgroup.map f.symm.toMonoidHom (commutator (Sdp 3)) :=
        ⟨(f g) ^ 2, h, rfl⟩
      rw [map_pow, MulEquiv.symm_apply_apply] at hmap
      have hle : Subgroup.map f.symm.toMonoidHom (commutator (Sdp 3)) ≤ commutator (Sdp 1) := by
        rw [Subgroup.map_le_iff_le_comap, commutator_eq_closure, Subgroup.closure_le]
        rintro _ ⟨x, y, rfl⟩
        change f.symm ⁅x, y⁆ ∈ commutator (Sdp 1)
        rw [map_commutatorElement]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      exact hle hmap
  -- Induced additive equivalence `P : L ≃+ L`
  let P : L ≃+ L :=
    { toFun := fun a => (f ⟨a, 0⟩).vec
      invFun := fun b => (f.symm ⟨b, 0⟩).vec
      left_inv := fun a => by
        dsimp only
        have h0 : (f ⟨a, 0⟩).exp = 0 := (hf_zero ⟨a, 0⟩).mp rfl
        have hmk : (⟨(f ⟨a, 0⟩).vec, 0⟩ : Sdp 3) = f ⟨a, 0⟩ := sdp_ext rfl h0.symm
        rw [hmk, MulEquiv.symm_apply_apply]
      right_inv := fun b => by
        dsimp only
        have h0 : (f.symm ⟨b, 0⟩).exp = 0 := by
          rw [hf_zero, MulEquiv.apply_symm_apply]
        have hmk : (⟨(f.symm ⟨b, 0⟩).vec, 0⟩ : Sdp 1) = f.symm ⟨b, 0⟩ := sdp_ext rfl h0.symm
        rw [hmk, MulEquiv.apply_symm_apply]
      map_add' := fun a b => by
        have hmul : (⟨a + b, 0⟩ : Sdp 1) = ⟨a, 0⟩ * ⟨b, 0⟩ := by
          apply sdp_ext <;> simp [sdp_mul_vec, sdp_mul_exp, shiftL_zero]
        have h0 : (f ⟨a, 0⟩).exp = 0 := (hf_zero ⟨a, 0⟩).mp rfl
        rw [hmul, map_mul, sdp_mul_vec, h0, mul_zero, shiftL_zero] }
  -- `ε := (f ⟨0, 1⟩).exp` satisfies `ε = ±1`
  set ε : ℤ := (f ⟨0, 1⟩).exp with hε_def
  set δ : ℤ := (f.symm ⟨0, 1⟩).exp with hδ_def
  have hf_exp : ∀ g : Sdp 1, (f g).exp = g.exp * ε := fun g => by
    have hfac : g = (⟨g.vec, 0⟩ : Sdp 1) * (⟨0, 1⟩ : Sdp 1) ^ g.exp := by
      rw [sdp_t_zpow]
      apply sdp_ext
      · exact Subtype.ext (by simp [sdp_mul_vec, shiftL, shift_zero_vec])
      · simp [sdp_mul_exp]
    have h0 : (f ⟨g.vec, 0⟩).exp = 0 := (hf_zero ⟨g.vec, 0⟩).mp rfl
    conv_lhs => rw [hfac, map_mul, map_zpow, sdp_mul_exp, h0, zero_add, sdp_zpow_exp]
  have hfs_exp : ∀ h : Sdp 3, (f.symm h).exp = h.exp * δ := fun h => by
    have hfac : h = (⟨h.vec, 0⟩ : Sdp 3) * (⟨0, 1⟩ : Sdp 3) ^ h.exp := by
      rw [sdp_t_zpow]
      apply sdp_ext
      · exact Subtype.ext (by simp [sdp_mul_vec, shiftL, shift_zero_vec])
      · simp [sdp_mul_exp]
    have h0 : (f.symm ⟨h.vec, 0⟩).exp = 0 := by
      rw [hf_zero, MulEquiv.apply_symm_apply]
    conv_lhs => rw [hfac, map_mul, map_zpow, sdp_mul_exp, h0, zero_add, sdp_zpow_exp]
  have hε_pm : ε = 1 ∨ ε = -1 := by
    have h1 : (f (f.symm ⟨0, 1⟩)).exp = 1 := by rw [MulEquiv.apply_symm_apply]
    rw [hf_exp, hfs_exp] at h1
    simp only [one_mul] at h1
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1 with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  -- Conjugation intertwining: `P (shiftL 1 a) = shiftL (3 * ε) (P a)`
  have hP_shift1 : ∀ a : L, P (shiftL 1 a) = shiftL (3 * ε) (P a) := fun a => by
    have hconj : (⟨0, 1⟩ : Sdp 1) * ⟨a, 0⟩ * (⟨0, 1⟩ : Sdp 1)⁻¹ = ⟨shiftL 1 a, 0⟩ := by
      apply sdp_ext
      · change (0 + shiftL (1 * 1) a) + shiftL (1 * (1 + 0)) (-shiftL (-(1 * 1)) 0) = shiftL 1 a
        have h0 : ∀ k : ℤ, shiftL k (0 : L) = 0 := fun k =>
          Subtype.ext (shift_zero_vec k)
        simp [h0]
      · change (1 + 0) + -1 = 0; ring
    have hfa : f ⟨a, 0⟩ = ⟨P a, 0⟩ := sdp_ext rfl ((hf_zero ⟨a, 0⟩).mp rfl)
    have hft : f ⟨0, 1⟩ = ⟨(f ⟨0, 1⟩).vec, ε⟩ := rfl
    have hres := congrArg (fun x => (f x).vec) hconj
    rw [map_mul, map_mul, map_inv, hfa, hft] at hres
    change (((f ⟨0, 1⟩).vec + shiftL (3 * ε) (P a)) +
        shiftL (3 * (ε + 0)) (-shiftL (-(3 * ε)) (f ⟨0, 1⟩).vec)) = P (shiftL 1 a) at hres
    rw [add_zero, shiftL_neg_vec, shiftL_add, show 3 * ε + -(3 * ε) = 0 by ring, shiftL_zero]
      at hres
    have hcancel : (f ⟨0, 1⟩).vec + shiftL (3 * ε) (P a) + -(f ⟨0, 1⟩).vec =
        shiftL (3 * ε) (P a) := by abel
    rw [hcancel] at hres
    exact hres.symm
  have hP_Q1 : ∀ a : L, P (Q1L 1 a) = Q1L (3 * ε) (P a) := fun a => by
    have h2 : P (shiftL 2 a) = shiftL (2 * (3 * ε)) (P a) := by
      rw [show (2 : ℤ) = 1 + 1 by decide, ← shiftL_add, hP_shift1, hP_shift1, shiftL_add]
      congr 1; ring
    simp only [Q1L, map_add, map_sub, map_zsmul, mul_one, h2, hP_shift1]
  have hP_seven : ∀ {a : L}, MemSevenL a → MemSevenL (P a) := fun ⟨b, hb⟩ =>
    ⟨P b, by rw [hb, map_zsmul]⟩
  -- Pigeonhole on `7^4 = 2401 > 49 = |ZMod 7 × ZMod 7|`
  let Φ : Fin 7 × Fin 7 × Fin 7 × Fin 7 → ZMod 7 × ZMod 7 :=
    fun q => (((P (combo q)).1 0 : ZMod 7), ((P (combo q)).1 1 : ZMod 7))
  have hlt : Fintype.card (ZMod 7 × ZMod 7) < Fintype.card (Fin 7 × Fin 7 × Fin 7 × Fin 7) := by
    simp [Fintype.card_prod, ZMod.card]
  obtain ⟨p, q, hne, hΦeq⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ hlt
  let u : L := P (combo p - combo q)
  have hu_q1 : MemSevenL (Q1L (3 * ε) u) := by
    have h1 : MemSevenL (Q1L 1 (combo p - combo q)) := by
      rw [show combo p - combo q = combo p + (-1 : ℤ) • combo q by simp [sub_eq_add_neg],
        Q1L_add, Q1L_zsmul]
      exact memSevenL_add (Q1L_combo p) (memSevenL_zsmul _ (Q1L_combo q))
    rw [show Q1L (3 * ε) u = P (Q1L 1 (combo p - combo q)) from (hP_Q1 _).symm]
    exact hP_seven h1
  have hu0 : (u.1 0 : ZMod 7) = 0 := by
    have h := congrArg Prod.fst hΦeq
    change ((P (combo p - combo q)).1 0 : ZMod 7) = 0
    rw [map_sub]
    simp only [AddSubgroup.coe_sub, Pi.sub_apply, Int.cast_sub]
    exact sub_eq_zero.mpr h
  have hu1 : (u.1 1 : ZMod 7) = 0 := by
    have h := congrArg Prod.snd hΦeq
    change ((P (combo p - combo q)).1 1 : ZMod 7) = 0
    rw [map_sub]
    simp only [AddSubgroup.coe_sub, Pi.sub_apply, Int.cast_sub]
    exact sub_eq_zero.mpr h
  have hu_seven : MemSevenL u := memSevenL_of_Q1L_three ε hε_pm hu_q1 hu0 hu1
  obtain ⟨c, hc⟩ := hu_seven
  have hcontra : MemSevenL (combo p - combo q) := by
    refine ⟨P.symm c, ?_⟩
    have := congrArg P.symm hc
    simpa [u, map_zsmul] using this
  exact combo_sub_not_memSevenL hne hcontra

end OMA.P_mo_120315

theorem OMA.solution : type_of% @OMA.S_mo_120315.main :=
  ⟨OMA.P_mo_120315.Sdp 1, OMA.P_mo_120315.Sdp 3, inferInstance, inferInstance,
    OMA.P_mo_120315.sdp_fg 1, OMA.P_mo_120315.sdp_fg 3,
    OMA.P_mo_120315.sdp_isTorsionFree 1, OMA.P_mo_120315.sdp_isTorsionFree 3,
    OMA.P_mo_120315.sdp_isVirtuallyAbelian 1, OMA.P_mo_120315.sdp_isVirtuallyAbelian 3,
    OMA.P_mo_120315.not_iso, ⟨OMA.P_mo_120315.isoProdZ.symm⟩⟩
