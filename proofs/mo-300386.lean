import OMAStatements.S_mo_300386

/-!
# Proof of MathOverflow 300386 (Kostant's Slice Theorem)

Let `L` be a finite-dimensional complex semisimple Lie algebra and `(h, e, f)` a principal
`sl₂`-triple (so `finrank ℂ (centralizerOf ℂ L e) = rank ℂ L`). For any `x ∈ f + gₑ`, we prove
`IsCompl (centralizerOf ℂ L e) (ad ℂ L x).range`.

The proof has three self-contained parts:
1. Complete reducibility of finite-dimensional `sl₂(ℂ)`-representations via the Casimir operator
   `C = H² + 2H + 4FE`, yielding nilpotency of `ad e` and the filtration step
   `ker (ad e)^(i + 1) ≤ ker (ad e)^i ⊔ (ad f) '' ker (ad e)^i` for all `i ≥ 1`.
2. Induction on `i` showing `ker (ad e)^i ≤ gₑ ⊔ (ad x).range`, hence `gₑ ⊔ (ad x).range = ⊤`.
3. A univariate polynomial rank argument along a line from `x` to a regular element `y₀` showing
   `rank ℂ L ≤ finrank ℂ (ad ℂ L x).ker` (using abelianness of Cartan subalgebras of semisimple
   Lie algebras). Combining with `finrank gₑ = rank L` and rank-nullity forces
   `gₑ ⊓ (ad x).range = ⊥`.
-/

namespace OMA.P_mo_300386

open LieAlgebra Module Submodule

universe u

/-! ### Part 1: Finite-dimensional `sl₂(ℂ)`-representations -/

/-- A representation of `sl₂(ℂ)` on a complex vector space `V`, given by three endomorphisms. -/
structure Sl2Action (V : Type*) [AddCommGroup V] [Module ℂ V] where
  H : Module.End ℂ V
  E : Module.End ℂ V
  F : Module.End ℂ V
  comm_EF : E * F - F * E = H
  comm_HE : H * E - E * H = (2 : ℂ) • E
  comm_HF : H * F - F * H = -((2 : ℂ) • F)

namespace Sl2Action

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A submodule `S ≤ V` is invariant under an `sl₂(ℂ)`-action. -/
def IsInv (A : Sl2Action V) (S : Submodule ℂ V) : Prop :=
  (∀ v ∈ S, A.H v ∈ S) ∧ (∀ v ∈ S, A.E v ∈ S) ∧ (∀ v ∈ S, A.F v ∈ S)

lemma isInv_bot (A : Sl2Action V) : A.IsInv ⊥ := by
  refine ⟨?_, ?_, ?_⟩ <;> (intro v hv; rw [mem_bot] at hv; simp [hv])

lemma isInv_top (A : Sl2Action V) : A.IsInv ⊤ :=
  ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩

lemma isInv_pow_E (A : Sl2Action V) {S : Submodule ℂ V} (hS : A.IsInv S) :
    ∀ (k : ℕ) {v : V}, v ∈ S → (A.E ^ k) v ∈ S := by
  intro k
  induction k with
  | zero => intro v hv; simpa using hv
  | succ k ih =>
    intro v hv
    rw [pow_succ', Module.End.mul_apply]
    exact hS.2.1 _ (ih hv)

/-- Restriction of an `sl₂(ℂ)`-action to an invariant submodule. -/
def restrict (A : Sl2Action V) (S : Submodule ℂ V) (hS : A.IsInv S) : Sl2Action S where
  H := A.H.restrict hS.1
  E := A.E.restrict hS.2.1
  F := A.F.restrict hS.2.2
  comm_EF := by
    ext ⟨v, hv⟩
    have := LinearMap.congr_fun A.comm_EF v
    simpa [Module.End.mul_apply, LinearMap.sub_apply] using this
  comm_HE := by
    ext ⟨v, hv⟩
    have := LinearMap.congr_fun A.comm_HE v
    simpa [Module.End.mul_apply, LinearMap.sub_apply] using this
  comm_HF := by
    ext ⟨v, hv⟩
    have := LinearMap.congr_fun A.comm_HF v
    simpa [Module.End.mul_apply, LinearMap.sub_apply] using this

/-- Induced `sl₂(ℂ)`-action on the quotient `V ⧸ S`. -/
def quotient (A : Sl2Action V) (S : Submodule ℂ V) (hS : A.IsInv S) : Sl2Action (V ⧸ S) where
  H := S.mapQ S A.H (fun v hv => hS.1 v hv)
  E := S.mapQ S A.E (fun v hv => hS.2.1 v hv)
  F := S.mapQ S A.F (fun v hv => hS.2.2 v hv)
  comm_EF := by
    apply Submodule.linearMap_qext S
    ext v
    have := congrArg (Submodule.mkQ S) (LinearMap.congr_fun A.comm_EF v)
    simpa [Module.End.mul_apply, LinearMap.sub_apply, Submodule.mapQ_apply] using this
  comm_HE := by
    apply Submodule.linearMap_qext S
    ext v
    have := congrArg (Submodule.mkQ S) (LinearMap.congr_fun A.comm_HE v)
    simpa [Module.End.mul_apply, LinearMap.sub_apply, Submodule.mapQ_apply] using this
  comm_HF := by
    apply Submodule.linearMap_qext S
    ext v
    have := congrArg (Submodule.mkQ S) (LinearMap.congr_fun A.comm_HF v)
    simpa [Module.End.mul_apply, LinearMap.sub_apply, Submodule.mapQ_apply] using this

/-- Action on `V →ₗ[ℂ] W` given by `(X • φ) v = B.X (φ v) - φ (A.X v)`. -/
def homEnd (X : Module.End ℂ V) (Y : Module.End ℂ W) : Module.End ℂ (V →ₗ[ℂ] W) where
  toFun φ := Y ∘ₗ φ - φ ∘ₗ X
  map_add' φ ψ := by ext v; simp [sub_eq_add_neg]; abel
  map_smul' c φ := by ext v; simp [smul_sub]

def homAction (A : Sl2Action V) (B : Sl2Action W) : Sl2Action (V →ₗ[ℂ] W) where
  H := homEnd A.H B.H
  E := homEnd A.E B.E
  F := homEnd A.F B.F
  comm_EF := by
    ext φ v
    have hA := LinearMap.congr_fun A.comm_EF v
    have hB := LinearMap.congr_fun B.comm_EF (φ v)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, homEnd, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply, map_sub] at hA hB ⊢
    rw [← hB, ← hA]
    simp only [map_sub]
    abel
  comm_HE := by
    ext φ v
    have hA := LinearMap.congr_fun A.comm_HE v
    have hB := LinearMap.congr_fun B.comm_HE (φ v)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, homEnd,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, map_sub] at hA hB ⊢
    have h3 : φ (A.H (A.E v)) - φ (A.E (A.H v)) = (2 : ℂ) • φ (A.E v) := by
      rw [← map_sub, hA, map_smul]
    rw [smul_sub, ← hB, ← h3]
    abel
  comm_HF := by
    ext φ v
    have hA := LinearMap.congr_fun A.comm_HF v
    have hB := LinearMap.congr_fun B.comm_HF (φ v)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.neg_apply,
      homEnd, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, map_sub] at hA hB ⊢
    have h3 : φ (A.H (A.F v)) - φ (A.F (A.H v)) = -((2 : ℂ) • φ (A.F v)) := by
      rw [← map_sub, hA, map_neg, map_smul]
    calc B.H (B.F (φ v)) - B.F (φ (A.H v)) - (B.H (φ (A.F v)) - φ (A.F (A.H v))) -
          (B.F (B.H (φ v)) - B.H (φ (A.F v)) - (B.F (φ (A.H v)) - φ (A.H (A.F v))))
        = (B.H (B.F (φ v)) - B.F (B.H (φ v))) - (φ (A.H (A.F v)) - φ (A.F (A.H v))) := by abel
      _ = -((2 : ℂ) • B.F (φ v)) - -((2 : ℂ) • φ (A.F v)) := by rw [hB, h3]
      _ = -((2 : ℂ) • (B.F (φ v) - φ (A.F v))) := by rw [smul_sub]; abel

/-- Submodule of linear maps `V →ₗ[ℂ] S` restricting to a scalar multiple of the identity on `S`. -/
def homScalarSubmodule (S : Submodule ℂ V) : Submodule ℂ (V →ₗ[ℂ] S) where
  carrier := {φ | ∃ c : ℂ, ∀ s : S, φ s.1 = c • s}
  add_mem' := by
    rintro φ ψ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    exact ⟨c₁ + c₂, fun s => by simp [h₁ s, h₂ s, add_smul]⟩
  zero_mem' := ⟨0, fun s => by simp⟩
  smul_mem' := by
    rintro a φ ⟨c, hc⟩
    exact ⟨a * c, fun s => by simp [hc s, mul_smul]⟩

/-- Submodule of linear maps `V →ₗ[ℂ] S` vanishing on `S`. -/
def homZeroSubmodule (S : Submodule ℂ V) : Submodule ℂ (V →ₗ[ℂ] S) where
  carrier := {φ | ∀ s : S, φ s.1 = 0}
  add_mem' := fun h₁ h₂ s => by simp [h₁ s, h₂ s]
  zero_mem' := fun s => by simp
  smul_mem' := fun a _ h s => by simp [h s]

/-- Every `sl₂(ℂ)`-action on a space of dimension at most 1 is trivial. -/
lemma eq_zero_of_finrank_le_one [Module.Finite ℂ V] (A : Sl2Action V) (hV : finrank ℂ V ≤ 1) :
    A.H = 0 ∧ A.E = 0 ∧ A.F = 0 := by
  have hcomm : ∀ X Y : Module.End ℂ V, X * Y = Y * X := by
    intro X Y
    by_cases h0 : finrank ℂ V = 0
    · have : Subsingleton V := finrank_zero_iff.mp h0
      ext v; exact Subsingleton.elim _ _
    · have h1 : finrank ℂ V = 1 := by omega
      let b : Basis (Fin 1) ℂ V := finBasisOfFinrankEq ℂ V h1
      have hspan : ∀ v : V, ∃ c : ℂ, v = c • b 0 := fun v =>
        ⟨b.repr v 0, by
          have := b.sum_repr v
          simpa [Fin.sum_univ_one] using this.symm⟩
      obtain ⟨cX, hcX⟩ := hspan (X (b 0))
      obtain ⟨cY, hcY⟩ := hspan (Y (b 0))
      ext v
      obtain ⟨c, rfl⟩ := hspan v
      simp only [Module.End.mul_apply, map_smul, hcX, hcY, smul_smul]
      rw [mul_comm cX cY]
  have hH : A.H = 0 := by rw [← A.comm_EF, hcomm A.E A.F, sub_self]
  have hE : A.E = 0 := by
    have h2 : (2 : ℂ) • A.E = 0 := by rw [← A.comm_HE, hH, zero_mul, mul_zero, sub_self]
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hF : A.F = 0 := by
    have h2 : -((2 : ℂ) • A.F) = 0 := by rw [← A.comm_HF, hH, zero_mul, mul_zero, sub_self]
    rw [neg_eq_zero] at h2
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  exact ⟨hH, hE, hF⟩

lemma H_apply_E (A : Sl2Action V) (v : V) : A.H (A.E v) = A.E (A.H v) + (2 : ℂ) • A.E v := by
  have := LinearMap.congr_fun A.comm_HE v
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at this
  exact eq_add_of_sub_eq' this

lemma H_apply_F (A : Sl2Action V) (v : V) : A.H (A.F v) = A.F (A.H v) - (2 : ℂ) • A.F v := by
  have := LinearMap.congr_fun A.comm_HF v
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply,
    LinearMap.smul_apply] at this
  rw [sub_eq_add_neg]
  exact eq_add_of_sub_eq' this

lemma E_apply_F (A : Sl2Action V) (v : V) : A.E (A.F v) = A.F (A.E v) + A.H v := by
  have := LinearMap.congr_fun A.comm_EF v
  simp only [LinearMap.sub_apply, Module.End.mul_apply] at this
  exact eq_add_of_sub_eq' this

lemma H_apply_E_pow (A : Sl2Action V) {v : V} {μ : ℂ} (hv : A.H v = μ • v) (n : ℕ) :
    A.H ((A.E ^ n) v) = (μ + 2 * (n : ℂ)) • (A.E ^ n) v := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, A.H_apply_E, ih, map_smul, ← add_smul]
    congr 1; push_cast; ring

lemma H_apply_F_pow (A : Sl2Action V) {v : V} {μ : ℂ} (hv : A.H v = μ • v) (n : ℕ) :
    A.H ((A.F ^ n) v) = (μ - 2 * (n : ℂ)) • (A.F ^ n) v := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, A.H_apply_F, ih, map_smul, ← sub_smul]
    congr 1; push_cast; ring

lemma E_apply_F_pow_succ (A : Sl2Action V) {v : V} {μ : ℂ}
    (hvH : A.H v = μ • v) (hvE : A.E v = 0) (n : ℕ) :
    A.E ((A.F ^ (n + 1)) v) = (((n : ℂ) + 1) * (μ - (n : ℂ))) • (A.F ^ n) v := by
  induction n with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, Module.End.one_apply, Nat.cast_zero, sub_zero,
      one_mul, A.E_apply_F, hvE, map_zero, zero_add, hvH]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, A.E_apply_F, ih, map_smul, A.H_apply_F_pow hvH,
      ← Module.End.mul_apply, ← pow_succ', ← add_smul]
    congr 1; push_cast; ring

/-- The Casimir operator `C = H² + 2H + 4FE`. -/
def casimir (A : Sl2Action V) : Module.End ℂ V :=
  A.H * A.H + (2 : ℂ) • A.H + (4 : ℂ) • (A.F * A.E)

lemma casimir_comm_H (A : Sl2Action V) : A.casimir * A.H = A.H * A.casimir := by
  have hHE : A.H * A.E = A.E * A.H + (2 : ℂ) • A.E := eq_add_of_sub_eq' A.comm_HE
  have hEH : A.E * A.H = A.H * A.E - (2 : ℂ) • A.E := eq_sub_of_add_eq hHE.symm
  have hHF : A.H * A.F = A.F * A.H - (2 : ℂ) • A.F := by
    rw [sub_eq_add_neg]; exact eq_add_of_sub_eq' A.comm_HF
  have hFH : A.F * A.H = A.H * A.F + (2 : ℂ) • A.F := eq_add_of_sub_eq hHF.symm
  have hFEH : A.F * A.E * A.H = A.H * (A.F * A.E) := by
    calc A.F * A.E * A.H = A.F * (A.E * A.H) := by rw [mul_assoc]
      _ = A.F * (A.H * A.E - (2 : ℂ) • A.E) := by rw [hEH]
      _ = (A.F * A.H) * A.E - (2 : ℂ) • (A.F * A.E) := by rw [mul_sub, mul_assoc, mul_smul_comm]
      _ = (A.H * A.F + (2 : ℂ) • A.F) * A.E - (2 : ℂ) • (A.F * A.E) := by rw [hFH]
      _ = A.H * (A.F * A.E) + (2 : ℂ) • (A.F * A.E) - (2 : ℂ) • (A.F * A.E) := by
          rw [add_mul, mul_assoc, smul_mul_assoc]
      _ = A.H * (A.F * A.E) := by abel
  simp only [casimir, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hFEH, mul_assoc]

lemma casimir_comm_E (A : Sl2Action V) : A.casimir * A.E = A.E * A.casimir := by
  have hHE : A.H * A.E = A.E * A.H + (2 : ℂ) • A.E := eq_add_of_sub_eq' A.comm_HE
  have hEF : A.E * A.F = A.F * A.E + A.H := eq_add_of_sub_eq' A.comm_EF
  have hH2E : A.H * A.H * A.E =
      A.E * (A.H * A.H) + (4 : ℂ) • (A.E * A.H) + (4 : ℂ) • A.E := by
    calc A.H * A.H * A.E = A.H * (A.H * A.E) := by rw [mul_assoc]
      _ = A.H * (A.E * A.H + (2 : ℂ) • A.E) := by rw [hHE]
      _ = (A.H * A.E) * A.H + (2 : ℂ) • (A.H * A.E) := by rw [mul_add, mul_assoc, mul_smul_comm]
      _ = (A.E * A.H + (2 : ℂ) • A.E) * A.H + (2 : ℂ) • (A.E * A.H + (2 : ℂ) • A.E) := by
          rw [hHE]
      _ = A.E * (A.H * A.H) + (2 : ℂ) • (A.E * A.H) +
            ((2 : ℂ) • (A.E * A.H) + (4 : ℂ) • A.E) := by
          rw [add_mul, mul_assoc, smul_mul_assoc, smul_add, smul_smul]; norm_num
      _ = A.E * (A.H * A.H) + (4 : ℂ) • (A.E * A.H) + (4 : ℂ) • A.E := by
          rw [← add_assoc, add_assoc (A.E * (A.H * A.H)), ← add_smul]; norm_num
  have hEFE : A.E * (A.F * A.E) = A.F * A.E * A.E + A.E * A.H + (2 : ℂ) • A.E := by
    calc A.E * (A.F * A.E) = (A.E * A.F) * A.E := by rw [mul_assoc]
      _ = (A.F * A.E + A.H) * A.E := by rw [hEF]
      _ = A.F * A.E * A.E + A.H * A.E := by rw [add_mul]
      _ = A.F * A.E * A.E + (A.E * A.H + (2 : ℂ) • A.E) := by rw [hHE]
      _ = A.F * A.E * A.E + A.E * A.H + (2 : ℂ) • A.E := by rw [add_assoc]
  have h8 : (4 : ℂ) • A.E + (4 : ℂ) • A.E = (8 : ℂ) • A.E := by rw [← add_smul]; norm_num
  calc A.casimir * A.E
      = A.H * A.H * A.E + (2 : ℂ) • (A.H * A.E) + (4 : ℂ) • (A.F * A.E * A.E) := by
          simp only [casimir, add_mul, smul_mul_assoc]
    _ = (A.E * (A.H * A.H) + (4 : ℂ) • (A.E * A.H) + (4 : ℂ) • A.E) +
          (2 : ℂ) • (A.E * A.H + (2 : ℂ) • A.E) + (4 : ℂ) • (A.F * A.E * A.E) := by
          rw [hH2E, hHE]
    _ = A.E * (A.H * A.H) + (2 : ℂ) • (A.E * A.H) +
          (4 : ℂ) • (A.F * A.E * A.E + A.E * A.H + (2 : ℂ) • A.E) := by
          simp only [smul_add, smul_smul]; norm_num; rw [← h8]; abel
    _ = A.E * (A.H * A.H) + (2 : ℂ) • (A.E * A.H) + (4 : ℂ) • (A.E * (A.F * A.E)) := by
          rw [hEFE]
    _ = A.E * A.casimir := by
          simp only [casimir, mul_add, mul_smul_comm]

lemma casimir_comm_F (A : Sl2Action V) : A.casimir * A.F = A.F * A.casimir := by
  have hHF : A.H * A.F = A.F * A.H - (2 : ℂ) • A.F := by
    rw [sub_eq_add_neg]; exact eq_add_of_sub_eq' A.comm_HF
  have hEF : A.E * A.F = A.F * A.E + A.H := eq_add_of_sub_eq' A.comm_EF
  have hH2F : A.H * A.H * A.F =
      A.F * (A.H * A.H) - (4 : ℂ) • (A.F * A.H) + (4 : ℂ) • A.F := by
    calc A.H * A.H * A.F = A.H * (A.H * A.F) := by rw [mul_assoc]
      _ = A.H * (A.F * A.H - (2 : ℂ) • A.F) := by rw [hHF]
      _ = (A.H * A.F) * A.H - (2 : ℂ) • (A.H * A.F) := by rw [mul_sub, mul_assoc, mul_smul_comm]
      _ = (A.F * A.H - (2 : ℂ) • A.F) * A.H - (2 : ℂ) • (A.F * A.H - (2 : ℂ) • A.F) := by
          rw [hHF]
      _ = A.F * (A.H * A.H) - (2 : ℂ) • (A.F * A.H) -
            ((2 : ℂ) • (A.F * A.H) - (4 : ℂ) • A.F) := by
          rw [sub_mul, mul_assoc, smul_mul_assoc, smul_sub, smul_smul]; norm_num
      _ = A.F * (A.H * A.H) - (4 : ℂ) • (A.F * A.H) + (4 : ℂ) • A.F := by
          have h4 : (4 : ℂ) • (A.F * A.H) = (2 : ℂ) • (A.F * A.H) + (2 : ℂ) • (A.F * A.H) := by
            rw [← add_smul]; norm_num
          rw [h4]; abel
  have hFEF : A.F * A.E * A.F = A.F * (A.F * A.E) + A.F * A.H := by
    calc A.F * A.E * A.F = A.F * (A.E * A.F) := by rw [mul_assoc]
      _ = A.F * (A.F * A.E + A.H) := by rw [hEF]
      _ = A.F * (A.F * A.E) + A.F * A.H := by rw [mul_add]
  calc A.casimir * A.F
      = A.H * A.H * A.F + (2 : ℂ) • (A.H * A.F) + (4 : ℂ) • (A.F * A.E * A.F) := by
          simp only [casimir, add_mul, smul_mul_assoc]
    _ = (A.F * (A.H * A.H) - (4 : ℂ) • (A.F * A.H) + (4 : ℂ) • A.F) +
          (2 : ℂ) • (A.F * A.H - (2 : ℂ) • A.F) + (4 : ℂ) • (A.F * (A.F * A.E) + A.F * A.H) := by
          rw [hH2F, hHF, hFEF]
    _ = A.F * (A.H * A.H) + (2 : ℂ) • (A.F * A.H) + (4 : ℂ) • (A.F * (A.F * A.E)) := by
          simp only [smul_sub, smul_add, smul_smul]; norm_num; abel
    _ = A.F * A.casimir := by
          simp only [casimir, mul_add, mul_smul_comm]

lemma isInv_ker_casimir (A : Sl2Action V) : A.IsInv (LinearMap.ker A.casimir) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have := LinearMap.congr_fun A.casimir_comm_H v
    simp only [Module.End.mul_apply] at this
    rw [this, hv, map_zero]
  · intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have := LinearMap.congr_fun A.casimir_comm_E v
    simp only [Module.End.mul_apply] at this
    rw [this, hv, map_zero]
  · intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have := LinearMap.congr_fun A.casimir_comm_F v
    simp only [Module.End.mul_apply] at this
    rw [this, hv, map_zero]

/-- Any nontrivial finite-dimensional `sl₂(ℂ)`-module has a primitive vector of natural weight `m`. -/
lemma exists_primitive_nat [Module.Finite ℂ V] [Nontrivial V] (A : Sl2Action V) :
    ∃ (m : ℕ) (v : V), v ≠ 0 ∧ A.H v = (m : ℂ) • v ∧ A.E v = 0 ∧
      (∀ k ≤ m, (A.F ^ k) v ≠ 0) ∧ (A.F ^ (m + 1)) v = 0 := by
  obtain ⟨μ₀, hμ₀⟩ := Module.End.exists_eigenvalue A.H
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := hμ₀.exists_hasEigenvector
  have hv₀H : A.H v₀ = μ₀ • v₀ := Module.End.mem_eigenspace_iff.mp hv₀_mem
  have hE_vanish : ∃ k : ℕ, (A.E ^ k) v₀ = 0 := by
    by_contra! hne
    let evals : ℕ → ℂ := fun k => μ₀ + 2 * (k : ℂ)
    have hinj : Function.Injective evals := by
      intro a b hab
      have h1 : (2 : ℂ) * (a : ℂ) = (2 : ℂ) * (b : ℂ) := add_left_cancel hab
      exact Nat.cast_injective (mul_left_cancel₀ (by norm_num) h1)
    have hvec : ∀ μ : Set.range evals,
        A.H.HasEigenvector μ.1 ((A.E ^ μ.2.choose) v₀) := fun ⟨μ, hμ⟩ => by
      refine ⟨?_, hne _⟩
      set k := hμ.choose
      have hk : evals k = μ := hμ.choose_spec
      rw [Module.End.mem_eigenspace_iff]
      change A.H ((A.E ^ k) v₀) = μ • (A.E ^ k) v₀
      rw [← hk]
      exact A.H_apply_E_pow hv₀H k
    have := (A.H.eigenvectors_linearIndependent (Set.range evals) _ hvec).finite
    exact (Set.infinite_range_of_injective hinj) (Set.toFinite _)
  obtain ⟨n₀, hn₀_ne, hn₀_zero⟩ :=
    Nat.exists_not_and_succ_of_not_zero_of_exists (by simpa using hv₀_ne) hE_vanish
  set v : V := (A.E ^ n₀) v₀
  set μ : ℂ := μ₀ + 2 * (n₀ : ℂ)
  have hvH : A.H v = μ • v := A.H_apply_E_pow hv₀H n₀
  have hvE : A.E v = 0 := by simpa [v, pow_succ', Module.End.mul_apply] using hn₀_zero
  have hF_vanish : ∃ k : ℕ, (A.F ^ k) v = 0 := by
    by_contra! hne
    let evals : ℕ → ℂ := fun k => μ - 2 * (k : ℂ)
    have hinj : Function.Injective evals := by
      intro a b hab
      have h1 : (2 : ℂ) * (a : ℂ) = (2 : ℂ) * (b : ℂ) := by
        have : μ - 2 * (a : ℂ) = μ - 2 * (b : ℂ) := hab
        linear_combination -this
      exact Nat.cast_injective (mul_left_cancel₀ (by norm_num) h1)
    have hvec : ∀ ν : Set.range evals,
        A.H.HasEigenvector ν.1 ((A.F ^ ν.2.choose) v) := fun ⟨ν, hν⟩ => by
      refine ⟨?_, hne _⟩
      set k := hν.choose
      have hk : evals k = ν := hν.choose_spec
      rw [Module.End.mem_eigenspace_iff]
      change A.H ((A.F ^ k) v) = ν • (A.F ^ k) v
      rw [← hk]
      exact A.H_apply_F_pow hvH k
    have := (A.H.eigenvectors_linearIndependent (Set.range evals) _ hvec).finite
    exact (Set.infinite_range_of_injective hinj) (Set.toFinite _)
  obtain ⟨m, hm_ne, hm_zero⟩ :=
    Nat.exists_not_and_succ_of_not_zero_of_exists (by simpa using hn₀_ne) hF_vanish
  have hμ_eq : μ = (m : ℂ) := by
    have h1 := A.E_apply_F_pow_succ hvH hvE m
    rw [hm_zero, map_zero, eq_comm, smul_eq_zero] at h1
    rcases h1 with hcoef | hvec
    · rcases mul_eq_zero.mp hcoef with h0 | hsub
      · exfalso; exact Nat.cast_add_one_ne_zero m h0
      · exact sub_eq_zero.mp hsub
    · exact absurd hvec hm_ne
  have hFk_ne : ∀ k ≤ m, (A.F ^ k) v ≠ 0 := by
    intro k hk hzero
    apply hm_ne
    have hdiff : m = (m - k) + k := by omega
    rw [hdiff, pow_add, Module.End.mul_apply, hzero, map_zero]
  exact ⟨m, v, hn₀_ne, hμ_eq ▸ hvH, hvE, hFk_ne, hm_zero⟩

/-- Codimension-1 splitting of `sl₂(ℂ)`-modules (strong induction on `finrank ℂ S`). -/
lemma split_codim_one_aux : ∀ (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (A : Sl2Action V) (S : Submodule ℂ V),
    A.IsInv S → finrank ℂ S = n → finrank ℂ (V ⧸ S) = 1 →
    ∃ T : Submodule ℂ V, A.IsInv T ∧ IsCompl S T := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ A S hS hn hq
    by_cases hS0 : n = 0
    · have hbot : S = ⊥ := finrank_eq_zero.mp (hn.trans hS0)
      refine ⟨⊤, A.isInv_top, ?_⟩
      rw [hbot]; exact isCompl_bot_top
    -- On `V ⧸ S` (dim 1), the quotient `sl₂`-action is trivial, so `H, E, F` map `V` into `S`.
    have hQ0 := (A.quotient S hS).eq_zero_of_finrank_le_one (by omega)
    have hmapS : ∀ v : V, A.H v ∈ S ∧ A.E v ∈ S ∧ A.F v ∈ S := by
      intro v
      refine ⟨?_, ?_, ?_⟩
      · rw [← Submodule.Quotient.mk_eq_zero]
        have := LinearMap.congr_fun hQ0.1 (Submodule.mkQ S v)
        simpa [Sl2Action.quotient, Submodule.mapQ_apply] using this
      · rw [← Submodule.Quotient.mk_eq_zero]
        have := LinearMap.congr_fun hQ0.2.1 (Submodule.mkQ S v)
        simpa [Sl2Action.quotient, Submodule.mapQ_apply] using this
      · rw [← Submodule.Quotient.mk_eq_zero]
        have := LinearMap.congr_fun hQ0.2.2 (Submodule.mkQ S v)
        simpa [Sl2Action.quotient, Submodule.mapQ_apply] using this
    -- Case 1: `S` has a proper nonzero invariant submodule `S₁`.
    by_cases hred : ∃ S₁ : Submodule ℂ V, S₁ < S ∧ S₁ ≠ ⊥ ∧ A.IsInv S₁
    · obtain ⟨S₁, hS₁_lt, hS₁_ne, hS₁_inv⟩ := hred
      have hS₁_pos : 0 < finrank ℂ S₁ := by
        by_contra h0
        have : finrank ℂ S₁ = 0 := by omega
        exact hS₁_ne (finrank_eq_zero.mp this)
      have hS₁_lt_n : finrank ℂ S₁ < n := by
        rw [← hn]
        exact Submodule.finrank_lt_finrank_of_lt hS₁_lt
      let Q := V ⧸ S₁
      let Aq : Sl2Action Q := A.quotient S₁ hS₁_inv
      let Sbar : Submodule ℂ Q := S.map (Submodule.mkQ S₁)
      have hSbar_inv : Aq.IsInv Sbar := by
        refine ⟨?_, ?_, ?_⟩
        · rintro _ ⟨v, hv, rfl⟩
          exact ⟨A.H v, hS.1 v hv, rfl⟩
        · rintro _ ⟨v, hv, rfl⟩
          exact ⟨A.E v, hS.2.1 v hv, rfl⟩
        · rintro _ ⟨v, hv, rfl⟩
          exact ⟨A.F v, hS.2.2 v hv, rfl⟩
      have hSbar_dim : finrank ℂ Sbar + finrank ℂ S₁ = finrank ℂ S := by
        have hker : LinearMap.ker ((Submodule.mkQ S₁).domRestrict S) = S₁.comap S.subtype := by
          ext ⟨x, hx⟩
          simp [Submodule.Quotient.mk_eq_zero]
        have hrange : LinearMap.range ((Submodule.mkQ S₁).domRestrict S) = Sbar := by
          ext y
          simp [Sbar]
        have hrn := LinearMap.finrank_range_add_finrank_ker ((Submodule.mkQ S₁).domRestrict S)
        rw [hrange, hker] at hrn
        have hcomap : finrank ℂ (S₁.comap S.subtype) = finrank ℂ S₁ := by
          have hle : S₁ ≤ S := hS₁_lt.le
          let e : S₁ ≃ₗ[ℂ] (S₁.comap S.subtype) :=
            { toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
              invFun := fun y => ⟨y.1.1, y.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          exact e.finrank_eq.symm
        rw [hcomap] at hrn
        exact hrn
      have hSbar_lt : finrank ℂ Sbar < n := by omega
      have hQ_dim : finrank ℂ (Q ⧸ Sbar) = 1 := by
        have h1 := Submodule.finrank_quotient_add_finrank S
        have h2 := Submodule.finrank_quotient_add_finrank S₁
        change finrank ℂ Q + finrank ℂ S₁ = finrank ℂ V at h2
        have h3 := Submodule.finrank_quotient_add_finrank Sbar
        omega
      obtain ⟨Ubar, hUbar_inv, hUbar_compl⟩ :=
        ih (finrank ℂ Sbar) hSbar_lt Q Aq Sbar hSbar_inv rfl hQ_dim
      let U : Submodule ℂ V := Ubar.comap (Submodule.mkQ S₁)
      have hU_inv : A.IsInv U := by
        refine ⟨?_, ?_, ?_⟩
        · intro v hv
          change Submodule.mkQ S₁ (A.H v) ∈ Ubar
          exact hUbar_inv.1 _ hv
        · intro v hv
          change Submodule.mkQ S₁ (A.E v) ∈ Ubar
          exact hUbar_inv.2.1 _ hv
        · intro v hv
          change Submodule.mkQ S₁ (A.F v) ∈ Ubar
          exact hUbar_inv.2.2 _ hv
      have hS₁_le_U : S₁ ≤ U := by
        intro v hv
        change Submodule.mkQ S₁ v ∈ Ubar
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S₁).mpr hv]
        exact Ubar.zero_mem
      have hSU_inf : S ⊓ U = S₁ := by
        apply le_antisymm
        · intro v ⟨hvS, hvU⟩
          have hmem : Submodule.mkQ S₁ v ∈ Sbar ⊓ Ubar := ⟨⟨v, hvS, rfl⟩, hvU⟩
          rw [hUbar_compl.inf_eq_bot, mem_bot] at hmem
          exact (Submodule.Quotient.mk_eq_zero S₁).mp hmem
        · exact le_inf hS₁_lt.le hS₁_le_U
      have hSU_sup : S ⊔ U = ⊤ := by
        rw [eq_top_iff]
        intro v _
        have hmem : Submodule.mkQ S₁ v ∈ Sbar ⊔ Ubar := by
          rw [hUbar_compl.sup_eq_top]; trivial
        rcases mem_sup.mp hmem with ⟨_, ⟨s, hs, rfl⟩, ubar, hubar, heq⟩
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective S₁ ubar
        have hsub : v - (s + u) ∈ S₁ := by
          rw [← Submodule.Quotient.mk_eq_zero]
          change S₁.mkQ (v - (s + u)) = 0
          rw [map_sub, map_add]
          exact sub_eq_zero.mpr heq.symm
        have hv_eq : v = s + (u + (v - (s + u))) := by abel
        rw [hv_eq]
        exact add_mem_sup hs (U.add_mem hubar (hS₁_le_U hsub))
      let S₁' : Submodule ℂ U := S₁.comap U.subtype
      have hS₁'_inv : (A.restrict U hU_inv).IsInv S₁' :=
        ⟨fun x hx => hS₁_inv.1 x.1 hx,
         fun x hx => hS₁_inv.2.1 x.1 hx,
         fun x hx => hS₁_inv.2.2 x.1 hx⟩
      have hS₁'_dim : finrank ℂ S₁' = finrank ℂ S₁ := by
        let e : S₁ ≃ₗ[ℂ] S₁' :=
          { toFun := fun x => ⟨⟨x.1, hS₁_le_U x.2⟩, x.2⟩
            invFun := fun y => ⟨y.1.1, y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact e.finrank_eq.symm
      have hU_quot_dim : finrank ℂ (U ⧸ S₁') = 1 := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq S U
        rw [hSU_sup, hSU_inf, finrank_top] at h1
        have h2 := Submodule.finrank_quotient_add_finrank S
        have h3 := Submodule.finrank_quotient_add_finrank S₁'
        omega
      obtain ⟨T', hT'_inv, hT'_compl⟩ :=
        ih (finrank ℂ S₁) hS₁_lt_n U (A.restrict U hU_inv) S₁' hS₁'_inv hS₁'_dim hU_quot_dim
      let T : Submodule ℂ V := T'.map U.subtype
      have hT_inv : A.IsInv T := by
        refine ⟨?_, ?_, ?_⟩
        · rintro _ ⟨x, hx, rfl⟩; exact ⟨(A.restrict U hU_inv).H x, hT'_inv.1 x hx, rfl⟩
        · rintro _ ⟨x, hx, rfl⟩; exact ⟨(A.restrict U hU_inv).E x, hT'_inv.2.1 x hx, rfl⟩
        · rintro _ ⟨x, hx, rfl⟩; exact ⟨(A.restrict U hU_inv).F x, hT'_inv.2.2 x hx, rfl⟩
      refine ⟨T, hT_inv, ⟨?_, ?_⟩⟩
      · rw [disjoint_iff, eq_bot_iff]
        rintro v ⟨hvS, ⟨x, hxT, rfl⟩⟩
        have hxS₁ : x ∈ S₁' := by
          change x.1 ∈ S₁
          rw [← hSU_inf]
          exact ⟨hvS, x.2⟩
        have hx0 : x ∈ S₁' ⊓ T' := ⟨hxS₁, hxT⟩
        rw [hT'_compl.inf_eq_bot, mem_bot] at hx0
        simp [hx0]
      · rw [codisjoint_iff, eq_top_iff]
        intro v _
        have hv : v ∈ S ⊔ U := by rw [hSU_sup]; trivial
        rcases mem_sup.mp hv with ⟨s, hs, u, hu, rfl⟩
        have hu' : (⟨u, hu⟩ : U) ∈ S₁' ⊔ T' := by rw [hT'_compl.sup_eq_top]; trivial
        rcases mem_sup.mp hu' with ⟨a, ha, b, hb, hab⟩
        have hu_eq : u = a.1 + b.1 := congrArg Subtype.val hab.symm
        rw [hu_eq, ← add_assoc]
        exact add_mem_sup (S.add_mem hs (hS₁_lt.le ha)) ⟨b, hb, rfl⟩
    -- Case 2: `S` is irreducible (no proper nonzero invariant submodule).
    push Not at hred
    -- Subcase 2a: `n = 1` (`finrank ℂ S = 1`).
    by_cases h1 : n = 1
    · have hS_zero := (A.restrict S hS).eq_zero_of_finrank_le_one (by omega)
      have hS_ann : ∀ s ∈ S, A.H s = 0 ∧ A.E s = 0 ∧ A.F s = 0 := by
        intro s hs
        refine ⟨?_, ?_, ?_⟩
        · exact congrArg Subtype.val (LinearMap.congr_fun hS_zero.1 ⟨s, hs⟩)
        · exact congrArg Subtype.val (LinearMap.congr_fun hS_zero.2.1 ⟨s, hs⟩)
        · exact congrArg Subtype.val (LinearMap.congr_fun hS_zero.2.2 ⟨s, hs⟩)
      have hH0 : A.H = 0 := by
        rw [← A.comm_EF]
        ext v
        simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.zero_apply]
        rw [(hS_ann _ (hmapS v).2.2).2.1, (hS_ann _ (hmapS v).2.1).2.2, sub_self]
      have hE0 : A.E = 0 := by
        have h2 : (2 : ℂ) • A.E = 0 := by rw [← A.comm_HE, hH0, zero_mul, mul_zero, sub_self]
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      have hF0 : A.F = 0 := by
        have h2 : -((2 : ℂ) • A.F) = 0 := by rw [← A.comm_HF, hH0, zero_mul, mul_zero, sub_self]
        rw [neg_eq_zero] at h2
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      obtain ⟨T, hT⟩ := Submodule.exists_isCompl S
      exact ⟨T, ⟨fun v _ => by simp [hH0], fun v _ => by simp [hE0], fun v _ => by simp [hF0]⟩, hT⟩
    -- Subcase 2b: `n ≥ 2` (`S` is a nontrivial irreducible `sl₂`-module of dim ≥ 2).
    have hn2 : 2 ≤ n := by omega
    have : Nontrivial S := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
    obtain ⟨m, v₀, hv₀_ne, hv₀H, hv₀E, _, hv₀F⟩ := (A.restrict S hS).exists_primitive_nat
    let w : ℕ → V := fun k => (A.F ^ k) v₀.1
    have hw_coe : ∀ k : ℕ, w k = (((A.restrict S hS).F ^ k) v₀).1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [w, pow_succ', Module.End.mul_apply, ih]; rfl
    have hw_mem : ∀ k : ℕ, w k ∈ S := fun k => by rw [hw_coe]; exact (((A.restrict S hS).F ^ k) v₀).2
    have hv₀H' : A.H v₀.1 = (m : ℂ) • v₀.1 := congrArg Subtype.val hv₀H
    have hv₀E' : A.E v₀.1 = 0 := congrArg Subtype.val hv₀E
    have hv₀F' : (A.F ^ (m + 1)) v₀.1 = 0 := by
      change w (m + 1) = 0
      rw [hw_coe (m + 1)]
      exact congrArg Subtype.val hv₀F
    let W : Submodule ℂ V := Submodule.span ℂ (Set.range fun k : Fin (m + 1) => w k.val)
    have hW_le : W ≤ S := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hw_mem k.val
    have hW_ne : W ≠ ⊥ := by
      intro hbot
      have hv_in : v₀.1 ∈ W := Submodule.subset_span ⟨⟨0, Nat.zero_lt_succ m⟩, rfl⟩
      rw [hbot, mem_bot] at hv_in
      exact hv₀_ne (Subtype.ext hv_in)
    have hW_inv : A.IsInv W := by
      refine ⟨?_, ?_, ?_⟩
      · intro v hv
        induction hv using Submodule.span_induction with
        | mem _ h =>
          rcases h with ⟨k, rfl⟩
          change A.H ((A.F ^ k.val) v₀.1) ∈ W
          rw [A.H_apply_F_pow hv₀H']
          exact W.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
        | zero => simp
        | add _ _ _ _ ih1 ih2 => rw [map_add]; exact W.add_mem ih1 ih2
        | smul c _ _ ih => rw [map_smul]; exact W.smul_mem c ih
      · intro v hv
        induction hv using Submodule.span_induction with
        | mem _ h =>
          rcases h with ⟨⟨k, hk⟩, rfl⟩
          cases k with
          | zero =>
            change A.E v₀.1 ∈ W
            rw [hv₀E']; exact W.zero_mem
          | succ k =>
            change A.E ((A.F ^ (k + 1)) v₀.1) ∈ W
            rw [A.E_apply_F_pow_succ hv₀H' hv₀E']
            exact W.smul_mem _ (Submodule.subset_span ⟨⟨k, by omega⟩, rfl⟩)
        | zero => simp
        | add _ _ _ _ ih1 ih2 => rw [map_add]; exact W.add_mem ih1 ih2
        | smul c _ _ ih => rw [map_smul]; exact W.smul_mem c ih
      · intro v hv
        induction hv using Submodule.span_induction with
        | mem _ h =>
          rcases h with ⟨⟨k, hk⟩, rfl⟩
          change A.F ((A.F ^ k) v₀.1) ∈ W
          rw [← Module.End.mul_apply, ← pow_succ']
          by_cases hkm : k + 1 < m + 1
          · exact Submodule.subset_span ⟨⟨k + 1, hkm⟩, rfl⟩
          · have : k = m := by omega
            subst this
            rw [hv₀F']; exact W.zero_mem
        | zero => simp
        | add _ _ _ _ ih1 ih2 => rw [map_add]; exact W.add_mem ih1 ih2
        | smul c _ _ ih => rw [map_smul]; exact W.smul_mem c ih
    have hW_eq_S : W = S := by
      by_contra hne
      exact hred W (lt_of_le_of_ne hW_le hne) hW_ne hW_inv
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      subst hm_eq
      have hW_eq_span : W = Submodule.span ℂ ({v₀.1} : Set V) := by
        simp only [W]
        congr 1
        ext x
        simp [w]
      have hcard : finrank ℂ W ≤ 1 := by
        rw [hW_eq_span]
        exact (finrank_span_singleton (Subtype.coe_ne_coe.mpr hv₀_ne)).le
      rw [hW_eq_S, hn] at hcard
      omega
    -- On `W = S`, `A.casimir` acts as the nonzero scalar `c = m * (m + 2)`.
    let c : ℂ := (m : ℂ) * ((m : ℂ) + 2)
    have hc_ne : c ≠ 0 := by
      apply mul_ne_zero
      · exact Nat.cast_ne_zero.mpr (by omega)
      · exact_mod_cast (show m + 2 ≠ 0 by omega)
    have hcas_v₀ : A.casimir v₀.1 = c • v₀.1 := by
      simp only [casimir, LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply,
        hv₀E', map_zero, smul_zero, add_zero, hv₀H', map_smul, smul_smul, ← add_smul, c]
      congr 1; ring
    have hcas_S : ∀ s ∈ S, A.casimir s = c • s := by
      intro s hs
      rw [← hW_eq_S] at hs
      induction hs using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨k, rfl⟩
        change A.casimir ((A.F ^ k.val) v₀.1) = c • (A.F ^ k.val) v₀.1
        have hcomm : Commute A.casimir A.F := A.casimir_comm_F
        have hpow := LinearMap.congr_fun (hcomm.pow_right k.val) v₀.1
        simp only [Module.End.mul_apply] at hpow
        rw [hpow, hcas_v₀, map_smul]
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [map_add, ih1, ih2, smul_add]
      | smul a _ _ ih => rw [map_smul, ih, smul_comm]
    have hcas_mem_S : ∀ v : V, A.casimir v ∈ S := by
      intro v
      simp only [casimir, LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply]
      exact S.add_mem (S.add_mem (hmapS _).1 (S.smul_mem _ (hmapS _).1))
        (S.smul_mem _ (hmapS _).2.2)
    -- Take `T = ker (A.casimir)`.
    refine ⟨LinearMap.ker A.casimir, A.isInv_ker_casimir, ⟨?_, ?_⟩⟩
    · rw [disjoint_iff, eq_bot_iff]
      intro v ⟨hvS, hvT⟩
      change v ∈ LinearMap.ker A.casimir at hvT
      rw [LinearMap.mem_ker, hcas_S v hvS, smul_eq_zero] at hvT
      exact hvT.resolve_left hc_ne
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have hv_split : v = c⁻¹ • A.casimir v + (v - c⁻¹ • A.casimir v) := by abel
      rw [hv_split]
      apply add_mem_sup
      · exact S.smul_mem _ (hcas_mem_S v)
      · rw [LinearMap.mem_ker, map_sub, map_smul, hcas_S _ (hcas_mem_S v),
          smul_smul, inv_mul_cancel₀ hc_ne, one_smul, sub_self]

lemma split_codim_one_of_surj_linear {M : Type u} [AddCommGroup M] [Module ℂ M]
    [Module.Finite ℂ M] (A : Sl2Action M) (K : Submodule ℂ M) (hK : A.IsInv K)
    (α : M →ₗ[ℂ] ℂ) (hker : LinearMap.ker α = K) (hsurj : Function.Surjective α) :
    ∃ L' : Submodule ℂ M, A.IsInv L' ∧ IsCompl K L' := by
  have hq : finrank ℂ (M ⧸ K) = 1 := by
    rw [← hker]
    exact (α.quotKerEquivOfSurjective hsurj).finrank_eq.trans (finrank_self ℂ)
  exact split_codim_one_aux (finrank ℂ K) M A K hK rfl hq

/-- Weyl's complete reducibility for `sl₂(ℂ)`-actions on finite-dimensional spaces. -/
lemma exists_inv_isCompl {V : Type u} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (A : Sl2Action V) (S : Submodule ℂ V) (hS : A.IsInv S) :
    ∃ T : Submodule ℂ V, A.IsInv T ∧ IsCompl S T := by
  by_cases hbot : S = ⊥
  · exact ⟨⊤, A.isInv_top, by rw [hbot]; exact isCompl_bot_top⟩
  by_cases htop : S = ⊤
  · exact ⟨⊥, A.isInv_bot, by rw [htop]; exact isCompl_top_bot⟩
  let B : Sl2Action S := A.restrict S hS
  let HA : Sl2Action (V →ₗ[ℂ] S) := A.homAction B
  let W : Submodule ℂ (V →ₗ[ℂ] S) := homScalarSubmodule S
  let W₀ : Submodule ℂ (V →ₗ[ℂ] S) := homZeroSubmodule S
  have hW₀_le : W₀ ≤ W := fun φ hφ => ⟨0, fun s => by simp [hφ s]⟩
  have hHA_maps : ∀ φ ∈ W, HA.H φ ∈ W₀ ∧ HA.E φ ∈ W₀ ∧ HA.F φ ∈ W₀ := by
    rintro φ ⟨c, hc⟩
    refine ⟨?_, ?_, ?_⟩
    · intro s
      change B.H (φ s.1) - φ (A.H s.1) = 0
      have hAs : A.H s.1 = (B.H s).1 := rfl
      rw [hc s, hAs, hc (B.H s), map_smul, sub_self]
    · intro s
      change B.E (φ s.1) - φ (A.E s.1) = 0
      have hAs : A.E s.1 = (B.E s).1 := rfl
      rw [hc s, hAs, hc (B.E s), map_smul, sub_self]
    · intro s
      change B.F (φ s.1) - φ (A.F s.1) = 0
      have hAs : A.F s.1 = (B.F s).1 := rfl
      rw [hc s, hAs, hc (B.F s), map_smul, sub_self]
  have hW_inv : HA.IsInv W :=
    ⟨fun φ hφ => hW₀_le (hHA_maps φ hφ).1,
     fun φ hφ => hW₀_le (hHA_maps φ hφ).2.1,
     fun φ hφ => hW₀_le (hHA_maps φ hφ).2.2⟩
  have hS_ne : ∃ s₀ : S, s₀ ≠ 0 := by
    by_contra! h
    apply hbot
    rw [eq_bot_iff]
    intro v hv
    exact congrArg Subtype.val (h ⟨v, hv⟩)
  obtain ⟨s₀, hs₀⟩ := hS_ne
  obtain ⟨T₀, hT₀⟩ := Submodule.exists_isCompl S
  let π : V →ₗ[ℂ] S := Submodule.projectionOnto S T₀ hT₀
  have hπ_left : ∀ s : S, π s.1 = s := fun s => Submodule.projectionOnto_apply_left hT₀ s
  have hπW : π ∈ W := ⟨1, fun s => by simp [hπ_left s]⟩
  let W₀' : Submodule ℂ W := W₀.comap W.subtype
  have hW₀'_inv : (HA.restrict W hW_inv).IsInv W₀' :=
    ⟨fun φ _ => (hHA_maps φ.1 φ.2).1,
     fun φ _ => (hHA_maps φ.1 φ.2).2.1,
     fun φ _ => (hHA_maps φ.1 φ.2).2.2⟩
  have hscalar_uniq : ∀ (φ : W) (c₁ c₂ : ℂ),
      (∀ s : S, φ.1 s.1 = c₁ • s) → (∀ s : S, φ.1 s.1 = c₂ • s) → c₁ = c₂ := by
    intro φ c₁ c₂ h₁ h₂
    have heq : (c₁ - c₂) • s₀ = 0 := by rw [sub_smul, ← h₁ s₀, ← h₂ s₀, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_right hs₀)
  let α : W →ₗ[ℂ] ℂ :=
    { toFun := fun φ => φ.2.choose
      map_add' := fun φ ψ =>
        hscalar_uniq (φ + ψ) _ (φ.2.choose + ψ.2.choose) (φ + ψ).2.choose_spec
          (fun s => by simp [φ.2.choose_spec s, ψ.2.choose_spec s, add_smul])
      map_smul' := fun a φ =>
        hscalar_uniq (a • φ) _ (a * φ.2.choose) (a • φ).2.choose_spec
          (fun s => by simp [φ.2.choose_spec s, mul_smul]) }
  have hα_ker : LinearMap.ker α = W₀' := by
    ext φ
    simp only [LinearMap.mem_ker, W₀', mem_comap, subtype_apply]
    constructor
    · intro h0 s
      have := φ.2.choose_spec s
      change φ.2.choose = 0 at h0
      rw [h0, zero_smul] at this
      exact this
    · intro h0
      exact hscalar_uniq φ φ.2.choose 0 φ.2.choose_spec (fun s => by simp [h0 s])
  have hα_surj : Function.Surjective α := by
    intro c
    refine ⟨c • ⟨π, hπW⟩, ?_⟩
    rw [map_smul]
    have h1 : α ⟨π, hπW⟩ = 1 :=
      hscalar_uniq ⟨π, hπW⟩ _ 1 hπW.choose_spec (fun s => by simp [hπ_left s])
    simp [h1]
  obtain ⟨L', hL'_inv, hL'_compl⟩ :=
    split_codim_one_of_surj_linear (HA.restrict W hW_inv) W₀' hW₀'_inv α hα_ker hα_surj
  have hL'_ne : L' ≠ ⊥ := by
    intro hL0
    have htop' : W₀' = ⊤ := by
      have := hL'_compl.sup_eq_top
      rwa [hL0, sup_bot_eq] at this
    have hπ0 : (⟨π, hπW⟩ : ↥W) ∈ W₀' := by rw [htop']; trivial
    have hs0 : π s₀.1 = 0 := hπ0 s₀
    rw [hπ_left s₀] at hs0
    exact hs₀ hs0
  obtain ⟨ψ', hψ'_mem, hψ'_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL'_ne
  have hψ'_comm : HA.H ψ'.1 = 0 ∧ HA.E ψ'.1 = 0 ∧ HA.F ψ'.1 = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · have hmem : (HA.restrict W hW_inv).H ψ' ∈ W₀' ⊓ L' :=
        ⟨(hHA_maps ψ'.1 ψ'.2).1, hL'_inv.1 ψ' hψ'_mem⟩
      rw [hL'_compl.inf_eq_bot, mem_bot] at hmem
      exact congrArg Subtype.val hmem
    · have hmem : (HA.restrict W hW_inv).E ψ' ∈ W₀' ⊓ L' :=
        ⟨(hHA_maps ψ'.1 ψ'.2).2.1, hL'_inv.2.1 ψ' hψ'_mem⟩
      rw [hL'_compl.inf_eq_bot, mem_bot] at hmem
      exact congrArg Subtype.val hmem
    · have hmem : (HA.restrict W hW_inv).F ψ' ∈ W₀' ⊓ L' :=
        ⟨(hHA_maps ψ'.1 ψ'.2).2.2, hL'_inv.2.2 ψ' hψ'_mem⟩
      rw [hL'_compl.inf_eq_bot, mem_bot] at hmem
      exact congrArg Subtype.val hmem
  obtain ⟨c, hc⟩ := ψ'.2
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hmem : ψ' ∈ W₀' ⊓ L' := ⟨fun s => by simp [hc s, hc0], hψ'_mem⟩
    rw [hL'_compl.inf_eq_bot, mem_bot] at hmem
    exact hψ'_ne hmem
  refine ⟨LinearMap.ker ψ'.1, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have h0 := LinearMap.congr_fun hψ'_comm.1 v
    change B.H (ψ'.1 v) - ψ'.1 (A.H v) = 0 at h0
    rw [hv, map_zero, zero_sub, neg_eq_zero] at h0
    exact h0
  · intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have h0 := LinearMap.congr_fun hψ'_comm.2.1 v
    change B.E (ψ'.1 v) - ψ'.1 (A.E v) = 0 at h0
    rw [hv, map_zero, zero_sub, neg_eq_zero] at h0
    exact h0
  · intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have h0 := LinearMap.congr_fun hψ'_comm.2.2 v
    change B.F (ψ'.1 v) - ψ'.1 (A.F v) = 0 at h0
    rw [hv, map_zero, zero_sub, neg_eq_zero] at h0
    exact h0
  · rw [disjoint_iff, eq_bot_iff]
    intro v ⟨hvS, hvT⟩
    change v ∈ LinearMap.ker ψ'.1 at hvT
    rw [LinearMap.mem_ker] at hvT
    have h1 := hc ⟨v, hvS⟩
    rw [hvT, eq_comm, smul_eq_zero] at h1
    exact congrArg Subtype.val (h1.resolve_left hc_ne)
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    let s : V := c⁻¹ • (ψ'.1 v).1
    have hv_eq : v = s + (v - s) := by abel
    rw [hv_eq]
    apply add_mem_sup
    · exact S.smul_mem _ (ψ'.1 v).2
    · rw [LinearMap.mem_ker, map_sub]
      have hs : ψ'.1 s = ψ'.1 v := by
        simp only [s, map_smul, hc (ψ'.1 v), smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
      rw [hs, sub_self]

/-- Helper for `E^r (F^k v)` on a primitive vector `v` of weight `m : ℕ`. -/
lemma E_pow_F_pow_lt (A : Sl2Action V) {v : V} {m : ℕ}
    (hvH : A.H v = (m : ℂ) • v) (hvE : A.E v = 0) :
    ∀ {r k : ℕ}, k < r → (A.E ^ r) ((A.F ^ k) v) = 0 := by
  intro r
  induction r with
  | zero => intro k hk; omega
  | succ r ih =>
    intro k hk
    cases k with
    | zero =>
      rw [pow_zero, Module.End.one_apply, pow_succ, Module.End.mul_apply, hvE, map_zero]
    | succ k =>
      rw [pow_succ, Module.End.mul_apply, A.E_apply_F_pow_succ hvH hvE, map_smul,
        ih (by omega), smul_zero]

lemma E_pow_F_pow_le (A : Sl2Action V) {v : V} {m : ℕ}
    (hvH : A.H v = (m : ℂ) • v) (hvE : A.E v = 0) :
    ∀ {r k : ℕ}, r ≤ k → k ≤ m →
      ∃ α : ℂ, α ≠ 0 ∧ (A.E ^ r) ((A.F ^ k) v) = α • (A.F ^ (k - r)) v := by
  intro r
  induction r with
  | zero =>
    intro k _ _
    exact ⟨1, one_ne_zero, by simp⟩
  | succ r ih =>
    intro k hrk hkm
    obtain ⟨α, hα, hEq⟩ := ih (by omega : r ≤ k) hkm
    have hk_eq : k - r = (k - (r + 1)) + 1 := by omega
    rw [pow_succ', Module.End.mul_apply, hEq, map_smul, hk_eq, A.E_apply_F_pow_succ hvH hvE,
      smul_smul]
    refine ⟨α * ((((k - (r + 1) : ℕ) : ℂ) + 1) * ((m : ℂ) - ((k - (r + 1) : ℕ) : ℂ))), ?_, rfl⟩
    apply mul_ne_zero hα (mul_ne_zero _ _)
    · exact Nat.cast_add_one_ne_zero _
    · rw [sub_ne_zero]
      exact_mod_cast (by omega : m ≠ k - (r + 1))

/-- Every finite-dimensional `sl₂(ℂ)`-module has `E` nilpotent and satisfies the filtration
step `ker E^(i + 1) ≤ ker E^i + F (ker E^i)` for all `i ≥ 1`. -/
lemma nilpotent_E_and_filtration_step : ∀ (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (A : Sl2Action V), finrank ℂ V = n →
    (∃ N : ℕ, A.E ^ N = 0) ∧
    (∀ i : ℕ, 1 ≤ i → ∀ w : V, (A.E ^ (i + 1)) w = 0 →
      ∃ u v : V, (A.E ^ i) u = 0 ∧ (A.E ^ i) v = 0 ∧ w = u + A.F v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ A hn
    by_cases h0 : n = 0
    · have : Subsingleton V := finrank_zero_iff.mp (hn.trans h0)
      exact ⟨⟨0, by ext v; exact Subsingleton.elim _ _⟩,
        fun i _ w _ => ⟨0, 0, map_zero _, map_zero _, Subsingleton.elim _ _⟩⟩
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
    obtain ⟨m, v₀, hv₀_ne, hv₀H, hv₀E, hv₀F_ne, hv₀F_zero⟩ := A.exists_primitive_nat
    let vec : Fin (m + 1) → V := fun k => (A.F ^ k.val) v₀
    have hvec_li : LinearIndependent ℂ vec := by
      let evals : Fin (m + 1) → ℂ := fun k => (m : ℂ) - 2 * (k.val : ℂ)
      have hinj : Function.Injective evals := by
        intro a b hab
        have h1 : (2 : ℂ) * (a.val : ℂ) = (2 : ℂ) * (b.val : ℂ) := by
          have : (m : ℂ) - 2 * (a.val : ℂ) = (m : ℂ) - 2 * (b.val : ℂ) := hab
          linear_combination -this
        exact Fin.ext (Nat.cast_injective (mul_left_cancel₀ (by norm_num) h1))
      have hhas : ∀ k : Fin (m + 1), A.H.HasEigenvector (evals k) (vec k) := fun k =>
        ⟨Module.End.mem_eigenspace_iff.mpr (A.H_apply_F_pow hv₀H k.val),
         hv₀F_ne k.val (Nat.lt_succ_iff.mp k.isLt)⟩
      let e : Fin (m + 1) ≃ Set.range evals := Equiv.ofInjective evals hinj
      have hli_range := A.H.eigenvectors_linearIndependent (Set.range evals)
        (fun μ => vec (e.symm μ)) (fun μ => by
          have hμ : evals (e.symm μ) = μ.1 := congrArg Subtype.val (e.apply_symm_apply μ)
          rw [← hμ]; exact hhas (e.symm μ))
      have hcomp := hli_range.comp e e.injective
      have heq : ((fun μ => vec (e.symm μ)) ∘ e) = vec := by ext k; simp
      rwa [heq] at hcomp
    let W : Submodule ℂ V := Submodule.span ℂ (Set.range vec)
    have hW_inv : A.IsInv W := by
      refine ⟨?_, ?_, ?_⟩
      · intro v hv
        induction hv using Submodule.span_induction with
        | mem _ h =>
          rcases h with ⟨k, rfl⟩
          change A.H ((A.F ^ k.val) v₀) ∈ W
          rw [A.H_apply_F_pow hv₀H]
          exact W.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
        | zero => simp
        | add _ _ _ _ ih1 ih2 => rw [map_add]; exact W.add_mem ih1 ih2
        | smul c _ _ ih => rw [map_smul]; exact W.smul_mem c ih
      · intro v hv
        induction hv using Submodule.span_induction with
        | mem _ h =>
          rcases h with ⟨⟨k, hk⟩, rfl⟩
          cases k with
          | zero => change A.E v₀ ∈ W; rw [hv₀E]; exact W.zero_mem
          | succ k =>
            change A.E ((A.F ^ (k + 1)) v₀) ∈ W
            rw [A.E_apply_F_pow_succ hv₀H hv₀E]
            exact W.smul_mem _ (Submodule.subset_span ⟨⟨k, by omega⟩, rfl⟩)
        | zero => simp
        | add _ _ _ _ ih1 ih2 => rw [map_add]; exact W.add_mem ih1 ih2
        | smul c _ _ ih => rw [map_smul]; exact W.smul_mem c ih
      · intro v hv
        induction hv using Submodule.span_induction with
        | mem _ h =>
          rcases h with ⟨⟨k, hk⟩, rfl⟩
          change A.F ((A.F ^ k) v₀) ∈ W
          rw [← Module.End.mul_apply, ← pow_succ']
          by_cases hkm : k + 1 < m + 1
          · exact Submodule.subset_span ⟨⟨k + 1, hkm⟩, rfl⟩
          · have : k = m := by omega
            subst this; rw [hv₀F_zero]; exact W.zero_mem
        | zero => simp
        | add _ _ _ _ ih1 ih2 => rw [map_add]; exact W.add_mem ih1 ih2
        | smul c _ _ ih => rw [map_smul]; exact W.smul_mem c ih
    have hW_pos : 0 < finrank ℂ W := by
      have hv_in : v₀ ∈ W := Submodule.subset_span ⟨⟨0, Nat.zero_lt_succ m⟩, rfl⟩
      have hne : W ≠ ⊥ := fun hb => hv₀_ne (by rw [hb, mem_bot] at hv_in; exact hv_in)
      by_contra hle
      exact hne (finrank_eq_zero.mp (by omega))
    have hW_nilp : ∀ w ∈ W, (A.E ^ (m + 1)) w = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨k, rfl⟩
        exact A.E_pow_F_pow_lt hv₀H hv₀E k.isLt
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [map_add, ih1, ih2, add_zero]
      | smul c _ _ ih => rw [map_smul, ih, smul_zero]
    have hW_filt : ∀ i : ℕ, 1 ≤ i → ∀ w ∈ W, (A.E ^ (i + 1)) w = 0 →
        ∃ u v : V, (A.E ^ i) u = 0 ∧ (A.E ^ i) v = 0 ∧ w = u + A.F v := by
      intro i hi w hw hEw
      rw [Submodule.mem_span_range_iff_exists_fun] at hw
      rcases hw with ⟨c, rfl⟩
      have hc_zero : ∀ k : Fin (m + 1), i + 1 ≤ k.val → c k = 0 := by
        let coeffOf : Fin (m + 1) → ℂ := fun k =>
          if h : i + 1 ≤ k.val then
            (A.E_pow_F_pow_le hv₀H hv₀E h (Nat.lt_succ_iff.mp k.isLt)).choose
          else 0
        have hcoeff_ne : ∀ k : Fin (m + 1), i + 1 ≤ k.val → coeffOf k ≠ 0 := fun k hk => by
          simp only [coeffOf, dif_pos hk]
          exact (A.E_pow_F_pow_le hv₀H hv₀E hk (Nat.lt_succ_iff.mp k.isLt)).choose_spec.1
        have hE_sum : (A.E ^ (i + 1)) (∑ k : Fin (m + 1), c k • vec k) =
            ∑ j : Fin (m + 1),
              (if hj : j.val + (i + 1) < m + 1 then
                c ⟨j.val + (i + 1), hj⟩ * coeffOf ⟨j.val + (i + 1), hj⟩
               else 0) • vec j := by
          rw [map_sum]
          have hterm : ∀ k : Fin (m + 1), (A.E ^ (i + 1)) (c k • vec k) =
              if i + 1 ≤ k.val then
                (c k * coeffOf k) • vec ⟨k.val - (i + 1), by omega⟩
              else 0 := by
            intro k
            rw [map_smul]
            by_cases hk : i + 1 ≤ k.val
            · rw [if_pos hk]
              have hspec : (A.E ^ (i + 1)) (vec k) = coeffOf k • vec ⟨k.val - (i + 1), by omega⟩ := by
                simp only [coeffOf, dif_pos hk, vec]
                exact (A.E_pow_F_pow_le hv₀H hv₀E hk (Nat.lt_succ_iff.mp k.isLt)).choose_spec.2
              rw [hspec, smul_smul]
            · rw [if_neg hk, A.E_pow_F_pow_lt hv₀H hv₀E (by omega), smul_zero]
          simp_rw [hterm]
          rw [← Finset.sum_filter (p := fun k : Fin (m + 1) => i + 1 ≤ k.val)]
          have hrhs_filt :
              ∑ j : Fin (m + 1),
                (if hj : j.val + (i + 1) < m + 1 then
                  c ⟨j.val + (i + 1), hj⟩ * coeffOf ⟨j.val + (i + 1), hj⟩
                 else 0) • vec j =
              ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.val + (i + 1) < m + 1),
                (if hj : j.val + (i + 1) < m + 1 then
                  c ⟨j.val + (i + 1), hj⟩ * coeffOf ⟨j.val + (i + 1), hj⟩
                 else 0) • vec j := by
            symm
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro j _ hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [dif_neg hj, zero_smul]
          rw [hrhs_filt]
          symm
          refine Finset.sum_bij (fun j hj => ⟨j.val + (i + 1), (Finset.mem_filter.mp hj).2⟩)
            ?_ ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          · intro j₁ _ j₂ _ h
            ext
            have := congrArg Fin.val h
            dsimp at this; omega
          · intro k hk
            have hk' : i + 1 ≤ k.val := (Finset.mem_filter.mp hk).2
            refine ⟨⟨k.val - (i + 1), by omega⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
            · ext; dsimp; omega
          · intro j hj
            have hj' : j.val + (i + 1) < m + 1 := (Finset.mem_filter.mp hj).2
            simp only [dif_pos hj']
            congr 2
            ext; dsimp; omega
        rw [hE_sum] at hEw
        have hcoef0 := Fintype.linearIndependent_iff.mp hvec_li _ hEw
        intro k hk
        have hj : k.val - (i + 1) < m + 1 := by omega
        have hstep := hcoef0 ⟨k.val - (i + 1), hj⟩
        have hlt : k.val - (i + 1) + (i + 1) < m + 1 := by omega
        rw [dif_pos hlt] at hstep
        have hk_eq : (⟨k.val - (i + 1) + (i + 1), hlt⟩ : Fin (m + 1)) = k := by
          ext; dsimp; omega
        rw [hk_eq] at hstep
        exact (mul_eq_zero.mp hstep).resolve_right (hcoeff_ne k hk)
      let u : V := ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => k.val < i), c k • vec k
      have huE : (A.E ^ i) u = 0 := by
        simp only [u, map_sum, map_smul]
        apply Finset.sum_eq_zero
        intro k hk
        have hki : k.val < i := (Finset.mem_filter.mp hk).2
        rw [A.E_pow_F_pow_lt hv₀H hv₀E hki, smul_zero]
      by_cases him : i < m + 1
      · let v : V := c ⟨i, him⟩ • vec ⟨i - 1, by omega⟩
        have hvE : (A.E ^ i) v = 0 := by
          simp only [v, map_smul, vec]
          rw [A.E_pow_F_pow_lt hv₀H hv₀E (by omega), smul_zero]
        refine ⟨u, v, huE, hvE, ?_⟩
        have hFv : A.F v = c ⟨i, him⟩ • vec ⟨i, him⟩ := by
          simp only [v, map_smul, vec]
          congr 1
          rw [← Module.End.mul_apply, ← pow_succ', show i - 1 + 1 = i by omega]
        rw [hFv]
        have hsplit : ∑ k : Fin (m + 1), c k • vec k =
            (∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => k.val < i), c k • vec k) +
            c ⟨i, him⟩ • vec ⟨i, him⟩ := by
          have hfilt : ∑ k : Fin (m + 1), c k • vec k =
              ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => k.val ≤ i), c k • vec k := by
            symm
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro k _ hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk
            rw [hc_zero k (by omega), zero_smul]
          rw [hfilt]
          have hset : Finset.univ.filter (fun k : Fin (m + 1) => k.val ≤ i) =
              insert ⟨i, him⟩ (Finset.univ.filter (fun k : Fin (m + 1) => k.val < i)) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            omega
          rw [hset, Finset.sum_insert]
          · rw [add_comm]
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; exact le_rfl
        exact hsplit
      · refine ⟨u, 0, huE, map_zero _, ?_⟩
        rw [map_zero, add_zero]
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro k _ hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
        have := k.isLt
        omega
    obtain ⟨T, hT_inv, hT_compl⟩ := A.exists_inv_isCompl W hW_inv
    have hT_dim : finrank ℂ T < n := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq W T
      rw [hT_compl.sup_eq_top, hT_compl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hn] at hsum
      omega
    obtain ⟨⟨N₂, hN₂⟩, hT_filt⟩ := ih (finrank ℂ T) hT_dim T (A.restrict T hT_inv) rfl
    have hT_pow_coe : ∀ (k : ℕ) (t : T), (((A.restrict T hT_inv).E ^ k) t).1 = (A.E ^ k) t.1 := by
      intro k
      induction k with
      | zero => intro t; rfl
      | succ k ihk =>
        intro t
        simp only [pow_succ', Module.End.mul_apply, ← ihk]
        rfl
    constructor
    · refine ⟨max (m + 1) N₂, ?_⟩
      ext v
      have hv : v ∈ W ⊔ T := by rw [hT_compl.sup_eq_top]; trivial
      rcases mem_sup.mp hv with ⟨w, hw, t, ht, rfl⟩
      rw [map_add, LinearMap.zero_apply]
      have h1 : (A.E ^ max (m + 1) N₂) w = 0 := by
        have hle : m + 1 ≤ max (m + 1) N₂ := le_max_left _ _
        rw [show max (m + 1) N₂ = (max (m + 1) N₂ - (m + 1)) + (m + 1) by omega,
          pow_add, Module.End.mul_apply, hW_nilp w hw, map_zero]
      have h2 : (A.E ^ max (m + 1) N₂) t = 0 := by
        have hle : N₂ ≤ max (m + 1) N₂ := le_max_right _ _
        have ht0 : (A.E ^ N₂) t = 0 := by
          rw [← hT_pow_coe N₂ ⟨t, ht⟩, hN₂]; rfl
        rw [show max (m + 1) N₂ = (max (m + 1) N₂ - N₂) + N₂ by omega,
          pow_add, Module.End.mul_apply, ht0, map_zero]
      rw [h1, h2, add_zero]
    · intro i hi v hEv
      have hv : v ∈ W ⊔ T := by rw [hT_compl.sup_eq_top]; trivial
      rcases mem_sup.mp hv with ⟨w, hw, t, ht, rfl⟩
      rw [map_add] at hEv
      have hEw_mem : (A.E ^ (i + 1)) w ∈ W := A.isInv_pow_E hW_inv (i + 1) hw
      have hEt_mem : (A.E ^ (i + 1)) t ∈ T := A.isInv_pow_E hT_inv (i + 1) ht
      have hEw0 : (A.E ^ (i + 1)) w = 0 := by
        have hmem : (A.E ^ (i + 1)) w ∈ W ⊓ T := by
          refine ⟨hEw_mem, ?_⟩
          have : (A.E ^ (i + 1)) w = -((A.E ^ (i + 1)) t) := eq_neg_of_add_eq_zero_left hEv
          rw [this]; exact T.neg_mem hEt_mem
        rw [hT_compl.inf_eq_bot, mem_bot] at hmem
        exact hmem
      have hEt0 : (A.E ^ (i + 1)) t = 0 := by rw [hEw0, zero_add] at hEv; exact hEv
      obtain ⟨u₁, v₁, hu₁, hv₁, hw_eq⟩ := hW_filt i hi w hw hEw0
      have hEt0' : ((A.restrict T hT_inv).E ^ (i + 1)) ⟨t, ht⟩ = 0 :=
        Subtype.ext (by rw [hT_pow_coe]; exact hEt0)
      obtain ⟨u₂, v₂, hu₂, hv₂, ht_eq⟩ := hT_filt i hi ⟨t, ht⟩ hEt0'
      refine ⟨u₁ + u₂.1, v₁ + v₂.1, ?_, ?_, ?_⟩
      · rw [map_add, hu₁, ← hT_pow_coe, hu₂]; simp
      · rw [map_add, hv₁, ← hT_pow_coe, hv₂]; simp
      · have ht_val : t = u₂.1 + A.F v₂.1 := congrArg Subtype.val ht_eq
        rw [hw_eq, ht_val, map_add]; abel

end Sl2Action

/-! ### Part 2: `centralizerOf ℂ L e ⊔ (ad ℂ L x).range = ⊤` -/

/-- Build the adjoint `Sl2Action` on `L` from `IsSl2Triple h e f`. -/
def sl2Ad {L : Type u} [LieRing L] [LieAlgebra ℂ L] {h e f : L}
    (t : IsSl2Triple h e f) : Sl2Action L where
  H := ad ℂ L h
  E := ad ℂ L e
  F := ad ℂ L f
  comm_EF := by
    ext v
    simp only [LinearMap.sub_apply, Module.End.mul_apply, ad_apply]
    rw [← t.lie_e_f, lie_lie]
  comm_HE := by
    ext v
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, ad_apply]
    rw [← smul_lie, ← t.lie_h_e_smul ℂ, lie_lie]
  comm_HF := by
    ext v
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply,
      LinearMap.smul_apply, ad_apply]
    rw [← lie_lie, t.lie_lie_smul_f ℂ, neg_lie, smul_lie]

lemma sup_centralizer_range_eq_top {L : Type u} [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]
    {h e f : L} (t : IsSl2Triple h e f) {x : L}
    (hx : x - f ∈ OMA.S_mo_300386.centralizerOf ℂ L e) :
    OMA.S_mo_300386.centralizerOf ℂ L e ⊔ (ad ℂ L x).range = ⊤ := by
  set z : L := x - f
  have hz : ⁅e, z⁆ = 0 := hx
  have hx_eq : x = f + z := by simp only [z]; abel
  have hcomm_ze : Commute (ad ℂ L z) (ad ℂ L e) := by
    change ad ℂ L z * ad ℂ L e = ad ℂ L e * ad ℂ L z
    ext v
    simp only [Module.End.mul_apply, ad_apply]
    have h1 : ⁅⁅e, z⁆, v⁆ = 0 := by rw [hz, zero_lie]
    rw [lie_lie] at h1
    exact (sub_eq_zero.mp h1).symm
  let A : Sl2Action L := sl2Ad t
  obtain ⟨⟨N, hN⟩, hfilt⟩ := Sl2Action.nilpotent_E_and_filtration_step (finrank ℂ L) L A rfl
  have hker_le : ∀ i : ℕ, 1 ≤ i →
      LinearMap.ker ((ad ℂ L e) ^ i) ≤ OMA.S_mo_300386.centralizerOf ℂ L e ⊔ (ad ℂ L x).range := by
    intro i hi
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases hi0 : i = 0
      · subst hi0
        simp [OMA.S_mo_300386.centralizerOf]
      · have hi1 : 1 ≤ i := by omega
        intro w hw
        rw [LinearMap.mem_ker] at hw
        obtain ⟨u, v, hu, hv, rfl⟩ := hfilt i hi1 w hw
        change ((ad ℂ L e) ^ i) u = 0 at hu
        change ((ad ℂ L e) ^ i) v = 0 at hv
        have huv : u - ⁅z, v⁆ ∈ LinearMap.ker ((ad ℂ L e) ^ i) := by
          rw [LinearMap.mem_ker, map_sub, hu, zero_sub, neg_eq_zero]
          have hpow := LinearMap.congr_fun (hcomm_ze.symm.pow_left i) v
          simp only [Module.End.mul_apply, ad_apply] at hpow
          rw [hpow, hv, lie_zero]
        have hw_eq : u + ⁅f, v⁆ = (u - ⁅z, v⁆) + ⁅x, v⁆ := by
          rw [hx_eq, add_lie]; abel
        change u + ⁅f, v⁆ ∈ OMA.S_mo_300386.centralizerOf ℂ L e ⊔ (ad ℂ L x).range
        rw [hw_eq]
        exact Submodule.add_mem _ (ih hi1 huv) (Submodule.mem_sup_right ⟨v, rfl⟩)
  rw [eq_top_iff]
  intro w _
  apply hker_le (N + 1) (by omega)
  rw [LinearMap.mem_ker, pow_succ', Module.End.mul_apply]
  have hNw : ((ad ℂ L e) ^ N) w = 0 := by
    change (A.E ^ N) w = 0
    rw [hN]; rfl
  rw [hNw, map_zero]

/-! ### Part 3: `rank ℂ L ≤ finrank ℂ (ad ℂ L x).ker` -/

/-- For a regular element `y` of a finite-dimensional complex Lie algebra, `engel ℂ y` is a
Cartan subalgebra. -/
lemma isCartanSubalgebra_engel_of_isRegular {L : Type u} [LieRing L] [LieAlgebra ℂ L]
    [Module.Finite ℂ L] {y : L} (hy : IsRegular ℂ y) :
    (LieSubalgebra.engel ℂ y).IsCartanSubalgebra := by
  have hcard : (finrank ℂ L : Cardinal) ≤ Cardinal.mk ℂ :=
    Cardinal.natCast_le_aleph0.trans (Cardinal.infinite_iff.mp inferInstance)
  refine ⟨?_, LieSubalgebra.normalizer_engel ℂ y⟩
  apply LieSubalgebra.isNilpotent_of_forall_le_engel
  intro z hz
  set Ey : {LieSubalgebra.engel ℂ w | w ∈ LieSubalgebra.engel ℂ y} :=
    ⟨LieSubalgebra.engel ℂ y, y, LieSubalgebra.self_mem_engel ℂ y, rfl⟩
  suffices IsBot Ey from @this ⟨LieSubalgebra.engel ℂ z, z, hz, rfl⟩
  apply LieAlgebra.engel_isBot_of_isMin hcard (LieSubalgebra.engel ℂ y) Ey le_rfl
  rintro ⟨_, w, hw, rfl⟩ hwy
  suffices finrank ℂ (LieSubalgebra.engel ℂ y) ≤ finrank ℂ (LieSubalgebra.engel ℂ w) by
    suffices LieSubalgebra.engel ℂ w = LieSubalgebra.engel ℂ y from this.ge
    apply LieSubalgebra.toSubmodule_injective
    exact Submodule.eq_of_le_of_finrank_le hwy this
  rw [(LieAlgebra.isRegular_iff_finrank_engel_eq_rank ℂ y).mp hy]
  exact LieAlgebra.rank_le_finrank_engel ℂ w

/-- For a regular element `y` of a finite-dimensional complex semisimple Lie algebra,
`rank ℂ L ≤ finrank ℂ (ad ℂ L y).ker`. -/
lemma rank_le_finrank_ker_of_isRegular {L : Type u} [LieRing L] [LieAlgebra ℂ L]
    [Module.Finite ℂ L] [Module.Free ℂ L] [IsSemisimple ℂ L] {y : L} (hy : IsRegular ℂ y) :
    rank ℂ L ≤ finrank ℂ (ad ℂ L y).ker := by
  have : (LieSubalgebra.engel ℂ y).IsCartanSubalgebra :=
    isCartanSubalgebra_engel_of_isRegular hy
  have : IsKilling ℂ L := inferInstance
  have : IsLieAbelian (LieSubalgebra.engel ℂ y) := inferInstance
  have hle : (LieSubalgebra.engel ℂ y : Submodule ℂ L) ≤ (ad ℂ L y).ker := by
    intro v hv
    rw [LinearMap.mem_ker, ad_apply]
    have h0 : ⁅(⟨y, LieSubalgebra.self_mem_engel ℂ y⟩ : LieSubalgebra.engel ℂ y),
        (⟨v, hv⟩ : LieSubalgebra.engel ℂ y)⁆ = 0 := by simp [trivial_lie_zero]
    exact congrArg Subtype.val h0
  rw [← (LieAlgebra.isRegular_iff_finrank_engel_eq_rank ℂ y).mp hy]
  exact Submodule.finrank_mono hle

/-- Every element `x` of a finite-dimensional complex semisimple Lie algebra satisfies
`rank ℂ L ≤ finrank ℂ (ad ℂ L x).ker`. -/
lemma rank_le_finrank_ker {L : Type u} [LieRing L] [LieAlgebra ℂ L]
    [Module.Finite ℂ L] [Module.Free ℂ L] [IsSemisimple ℂ L] (x : L) :
    rank ℂ L ≤ finrank ℂ (ad ℂ L x).ker := by
  by_contra hlt
  push Not at hlt
  obtain ⟨y₀, hy₀⟩ := LieAlgebra.exists_isRegular ℂ L
  set d : ℕ := finrank ℂ L
  set r : ℕ := rank ℂ L
  set k : ℕ := d - r + 1
  have hrn_x := LinearMap.finrank_range_add_finrank_ker (ad ℂ L x)
  change finrank ℂ (ad ℂ L x).range + finrank ℂ (ad ℂ L x).ker = d at hrn_x
  have hr_le_d : r ≤ d := LieAlgebra.rank_le_finrank ℂ L
  have hk_le_range : k ≤ finrank ℂ (ad ℂ L x).range := by omega
  have hk_le_d : k ≤ d := by omega
  let bR : Basis (Fin (finrank ℂ (ad ℂ L x).range)) ℂ (ad ℂ L x).range :=
    Module.finBasis ℂ (ad ℂ L x).range
  let v : Fin k → L := fun j => (bR ⟨j.val, lt_of_lt_of_le j.isLt hk_le_range⟩).1
  have hv_mem : ∀ j : Fin k, v j ∈ (ad ℂ L x).range := fun j =>
    (bR ⟨j.val, lt_of_lt_of_le j.isLt hk_le_range⟩).2
  let u : Fin k → L := fun j => (hv_mem j).choose
  have hu_spec : ∀ j : Fin k, ad ℂ L x (u j) = v j := fun j => (hv_mem j).choose_spec
  have hv_li : LinearIndependent ℂ v := by
    have hinj : Function.Injective (fun j : Fin k => (⟨j.val, lt_of_lt_of_le j.isLt hk_le_range⟩ :
        Fin (finrank ℂ (ad ℂ L x).range))) :=
      fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
    have h1 : LinearIndependent ℂ (fun j : Fin k => bR ⟨j.val, lt_of_lt_of_le j.isLt hk_le_range⟩) :=
      bR.linearIndependent.comp _ hinj
    exact h1.map' (ad ℂ L x).range.subtype (Submodule.ker_subtype _)
  let S : Submodule ℂ L := Submodule.span ℂ (Set.range v)
  obtain ⟨T, hT_compl⟩ := Submodule.exists_isCompl S
  have hS_dim : finrank ℂ S = k := by
    rw [finrank_span_eq_card hv_li, Fintype.card_fin]
  have hT_dim : finrank ℂ T = d - k := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq S T
    rw [hT_compl.sup_eq_top, hT_compl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hS_dim] at h1
    omega
  let bT : Basis (Fin (d - k)) ℂ T := Module.finBasisOfFinrankEq ℂ T hT_dim
  let b : Basis (Fin d) ℂ L := Module.finBasis ℂ L
  let M_poly : Matrix (Fin d) (Fin d) (Polynomial ℂ) := fun i j =>
    if hj : j.val < k then
      Polynomial.C (b.repr (ad ℂ L x (u ⟨j.val, hj⟩)) i) +
        Polynomial.X * Polynomial.C (b.repr (ad ℂ L (y₀ - x) (u ⟨j.val, hj⟩)) i)
    else
      Polynomial.C (b.repr (bT ⟨j.val - k, by omega⟩).1 i)
  let p : Polynomial ℂ := M_poly.det
  have hp_eval : ∀ t : ℂ, p.eval t = (M_poly.map (Polynomial.evalRingHom t)).det := fun t => by
    change Polynomial.evalRingHom t M_poly.det = _
    exact RingHom.map_det (Polynomial.evalRingHom t) M_poly
  have hp_zero : p.eval 0 ≠ 0 := by
    rw [hp_eval 0]
    let M0 : Matrix (Fin d) (Fin d) ℂ := M_poly.map (Polynomial.evalRingHom 0)
    change M0.det ≠ 0
    let colVec : Fin d → L := fun j =>
      if hj : j.val < k then v ⟨j.val, hj⟩ else (bT ⟨j.val - k, by omega⟩).1
    have hcol_eq : (fun j i => M0 i j) = fun j => (b.repr (colVec j) : Fin d → ℂ) := by
      ext j i
      change Polynomial.eval 0 (M_poly i j) = (b.repr (colVec j)) i
      simp only [M_poly, colVec]
      by_cases hj : j.val < k
      · simp [dif_pos hj, hu_spec]
      · simp [dif_neg hj]
    have hcolVec_li : LinearIndependent ℂ colVec := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsplit : ∑ j : Fin d, g j • colVec j =
          (∑ j : Fin k, g ⟨j.val, lt_of_lt_of_le j.isLt hk_le_d⟩ • v j) +
          (∑ j : Fin (d - k), g ⟨j.val + k, by omega⟩ • (bT j).1) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => j.val < k)]
        congr 1
        · refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j _
            refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hk_le_d⟩, ?_, by ext; rfl⟩
            simp [j.isLt]
          · intro j hj
            have hj' : j.val < k := (Finset.mem_filter.mp hj).2
            simp [colVec, dif_pos hj']
        · refine Finset.sum_bij
            (fun j hj => ⟨j.val - k, by
              have h1 := j.isLt
              have h2 : ¬ j.val < k := (Finset.mem_filter.mp hj).2
              omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a ha b hb h
            have ha' : ¬ a.val < k := (Finset.mem_filter.mp ha).2
            have hb' : ¬ b.val < k := (Finset.mem_filter.mp hb).2
            have hv := congrArg Fin.val h
            dsimp at hv; exact Fin.ext (by omega)
          · intro j _
            have hj_lt := j.isLt
            refine ⟨⟨j.val + k, by omega⟩, ?_, by ext; dsimp; omega⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; omega
          · intro j hj
            have hj' : ¬ j.val < k := (Finset.mem_filter.mp hj).2
            have hidx : (⟨j.val - k + k, by omega⟩ : Fin d) = j := by ext; dsimp; omega
            simp only [colVec, dif_neg hj', hidx]
      rw [hsplit] at hg
      have hS_mem : ∑ j : Fin k, g ⟨j.val, lt_of_lt_of_le j.isLt hk_le_d⟩ • v j ∈ S :=
        S.sum_mem fun j _ => S.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
      have hT_mem : ∑ j : Fin (d - k), g ⟨j.val + k, by omega⟩ • (bT j).1 ∈ T :=
        T.sum_mem fun j _ => T.smul_mem _ (bT j).2
      have hS0 : ∑ j : Fin k, g ⟨j.val, lt_of_lt_of_le j.isLt hk_le_d⟩ • v j = 0 := by
        have hmem : (∑ j : Fin k, g ⟨j.val, lt_of_lt_of_le j.isLt hk_le_d⟩ • v j) ∈ S ⊓ T := by
          refine ⟨hS_mem, ?_⟩
          have : (∑ j : Fin k, g ⟨j.val, lt_of_lt_of_le j.isLt hk_le_d⟩ • v j) =
              -(∑ j : Fin (d - k), g ⟨j.val + k, by omega⟩ • (bT j).1) :=
            eq_neg_of_add_eq_zero_left hg
          rw [this]; exact T.neg_mem hT_mem
        rw [hT_compl.inf_eq_bot, mem_bot] at hmem
        exact hmem
      have hT0 : ∑ j : Fin (d - k), g ⟨j.val + k, by omega⟩ • (bT j).1 = 0 := by
        rw [hS0, zero_add] at hg; exact hg
      have hT0' : ∑ j : Fin (d - k), g ⟨j.val + k, by omega⟩ • bT j = 0 := by
        apply Subtype.ext
        simpa [AddSubmonoidClass.coe_finsetSum] using hT0
      have hg1 := Fintype.linearIndependent_iff.mp hv_li _ hS0
      have hg2 := Fintype.linearIndependent_iff.mp bT.linearIndependent _ hT0'
      intro j
      by_cases hj : j.val < k
      · exact hg1 ⟨j.val, hj⟩
      · have := hg2 ⟨j.val - k, by omega⟩
        have hidx : (⟨j.val - k + k, by omega⟩ : Fin d) = j := by ext; dsimp; omega
        rwa [hidx] at this
    have hli_cols : LinearIndependent ℂ (fun j => (b.repr (colVec j) : Fin d → ℂ)) := by
      have h1 := hcolVec_li.map' b.repr.toLinearMap b.repr.ker
      have h2 := h1.map' (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin d)).toLinearMap
        (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin d)).ker
      exact h2
    have hli_M0 : LinearIndependent ℂ (fun j i => M0 i j) := by
      rw [hcol_eq]; exact hli_cols
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M0).mp
      (Matrix.linearIndependent_cols_iff_isUnit.mp hli_M0))
  have hp_ne : p ≠ 0 := fun h => hp_zero (by simp [h])
  -- Define `q : Polynomial ℂ` testing regularity along `z(t) = x + t • (y₀ - x)`.
  let : LieRing (Module.End ℂ L) := LieRing.ofAssociativeRing
  let q : Polynomial ℂ :=
    MvPolynomial.aeval
      (fun i : Fin d => Polynomial.C (b.repr x i) + Polynomial.X * Polynomial.C (b.repr (y₀ - x) i))
      ((LinearMap.polyCharpoly (ad ℂ L).toLinearMap b).coeff r)
  have hq_eval : ∀ t : ℂ, q.eval t ≠ 0 ↔ IsRegular ℂ (x + t • (y₀ - x)) := by
    intro t
    rw [LieAlgebra.isRegular_iff_coeff_polyCharpoly_rank_ne_zero ℂ b]
    have hcomp : q.eval t = MvPolynomial.eval (b.repr (x + t • (y₀ - x)))
        ((LinearMap.polyCharpoly (ad ℂ L).toLinearMap b).coeff r) := by
      have h1 : q.eval t = Polynomial.aeval t q := (Polynomial.aeval_def t q).symm ▸ rfl
      rw [h1]
      dsimp only [q]
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      simp only [MvPolynomial.aeval_def, Algebra.algebraMap_self]
      change MvPolynomial.eval _ _ = MvPolynomial.eval _ _
      have hfun : (fun i : Fin d =>
          (Polynomial.aeval t)
            (Polynomial.C ((b.repr x) i) + Polynomial.X * Polynomial.C ((b.repr (y₀ - x)) i))) =
          ⇑(b.repr (x + t • (y₀ - x))) := by
        funext i
        simp [map_add, map_smul]
      rw [hfun]
    rw [hcomp]
  have hq_one : q.eval 1 ≠ 0 := by
    rw [hq_eval 1, one_smul, add_sub_cancel]
    exact hy₀
  have hq_ne : q ≠ 0 := fun h => hq_one (by simp [h])
  have hpq_ne : p * q ≠ 0 := mul_ne_zero hp_ne hq_ne
  obtain ⟨t, ht⟩ : ∃ t : ℂ, (p * q).eval t ≠ 0 := by
    obtain ⟨t, _, ht⟩ := Set.Infinite.exists_notMem_finset (Set.infinite_univ (α := ℂ))
      (p * q).roots.toFinset
    refine ⟨t, fun h0 => ht ?_⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpq_ne).mpr h0)
  rw [Polynomial.eval_mul] at ht
  have hpt : p.eval t ≠ 0 := left_ne_zero_of_mul ht
  have hqt : q.eval t ≠ 0 := right_ne_zero_of_mul ht
  set z : L := x + t • (y₀ - x)
  have hz_reg : IsRegular ℂ z := (hq_eval t).mp hqt
  have hz_ker : r ≤ finrank ℂ (ad ℂ L z).ker := rank_le_finrank_ker_of_isRegular hz_reg
  have hz_rn := LinearMap.finrank_range_add_finrank_ker (ad ℂ L z)
  have hk_le_z : k ≤ finrank ℂ (ad ℂ L z).range := by
    rw [hp_eval t] at hpt
    let Mt : Matrix (Fin d) (Fin d) ℂ := M_poly.map (Polynomial.evalRingHom t)
    have hcols_li : LinearIndependent ℂ (fun j : Fin d => fun i : Fin d => Mt i j) :=
      Matrix.linearIndependent_cols_of_det_ne_zero hpt
    have hfirst_li : LinearIndependent ℂ (fun j : Fin k =>
        (b.repr (ad ℂ L z (u j)) : Fin d → ℂ)) := by
      have hinj : Function.Injective (fun j : Fin k => (⟨j.val, lt_of_lt_of_le j.isLt hk_le_d⟩ : Fin d)) :=
        fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
      have hcomp := hcols_li.comp _ hinj
      have heq : ((fun j i => Mt i j) ∘ fun j : Fin k => (⟨j.val, lt_of_lt_of_le j.isLt hk_le_d⟩ : Fin d)) =
          fun j : Fin k => (b.repr (ad ℂ L z (u j)) : Fin d → ℂ) := by
        ext j i
        change Polynomial.eval t (M_poly i ⟨j.val, lt_of_lt_of_le j.isLt hk_le_d⟩) =
          (b.repr (ad ℂ L z (u j))) i
        simp only [M_poly, dif_pos j.isLt, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, z, map_add, map_smul, LinearMap.add_apply,
          LinearMap.smul_apply, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
      rwa [heq] at hcomp
    have hadz_li : LinearIndependent ℂ (fun j : Fin k =>
        (⟨ad ℂ L z (u j), ⟨u j, rfl⟩⟩ : (ad ℂ L z).range)) := by
      have hL : LinearIndependent ℂ (fun j : Fin k => ad ℂ L z (u j)) := by
        let eFun : (Fin d → ℂ) ≃ₗ[ℂ] L :=
          (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin d)).symm.trans b.repr.symm
        have h1 := hfirst_li.map' eFun.toLinearMap eFun.ker
        have heq : (eFun.toLinearMap ∘ fun j : Fin k => (b.repr (ad ℂ L z (u j)) : Fin d → ℂ)) =
            fun j : Fin k => ad ℂ L z (u j) := by
          ext j
          simp [eFun]
        rwa [heq] at h1
      exact LinearIndependent.of_comp (ad ℂ L z).range.subtype hL
    simpa [Fintype.card_fin] using hadz_li.fintype_card_le_finrank
  omega

end OMA.P_mo_300386

theorem OMA.solution : type_of% @OMA.S_mo_300386.main := by
  intro L _ _ _ _ _ h e f ht hreg x hx
  have hsup : OMA.S_mo_300386.centralizerOf ℂ L e ⊔ (LieAlgebra.ad ℂ L x).range = ⊤ :=
    OMA.P_mo_300386.sup_centralizer_range_eq_top ht hx
  have hker : LieAlgebra.rank ℂ L ≤ Module.finrank ℂ (LieAlgebra.ad ℂ L x).ker :=
    OMA.P_mo_300386.rank_le_finrank_ker x
  have hrn := LinearMap.finrank_range_add_finrank_ker (LieAlgebra.ad ℂ L x)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (OMA.S_mo_300386.centralizerOf ℂ L e) (LieAlgebra.ad ℂ L x).range
  rw [hsup, finrank_top, hreg] at hdim
  have hinf0 : Module.finrank ℂ
      ↥(OMA.S_mo_300386.centralizerOf ℂ L e ⊓ (LieAlgebra.ad ℂ L x).range) = 0 := by omega
  have hinf : OMA.S_mo_300386.centralizerOf ℂ L e ⊓ (LieAlgebra.ad ℂ L x).range = ⊥ :=
    Submodule.finrank_eq_zero.mp hinf0
  exact ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr hsup⟩
