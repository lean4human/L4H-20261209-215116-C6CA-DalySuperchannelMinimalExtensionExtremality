import Mathlib

open scoped TensorProduct BigOperators ComplexOrder MatrixOrder

abbrev DalyRemark41.MatrixMap (A B : Type*) :=
  Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ

open DalyRemark41 (MatrixMap)

/-- Change from a tensor product of standard matrix bases to matrix units on pairs. -/
private noncomputable def DalyRemark41.kronTransport (A B C D : Type*)
    [Fintype A] [DecidableEq A] [Fintype B] [Fintype C] [DecidableEq C] [Fintype D] :
    ((Matrix A A ℂ ⊗[ℂ] Matrix C C ℂ) →ₗ[ℂ] (Matrix B B ℂ ⊗[ℂ] Matrix D D ℂ)) →ₗ[ℂ]
      MatrixMap (A × C) (B × D) :=
  (Matrix.toLin (Matrix.stdBasis ℂ (A × C) (A × C))
    (Matrix.stdBasis ℂ (B × D) (B × D))).toLinearMap ∘ₗ
    (Matrix.reindexLinearEquiv ℂ ℂ (Equiv.prodProdProdComm B B D D)
      (Equiv.prodProdProdComm A A C C)).toLinearMap ∘ₗ
    (LinearMap.toMatrix
      (Module.Basis.tensorProduct (Matrix.stdBasis ℂ A A) (Matrix.stdBasis ℂ C C))
      (Module.Basis.tensorProduct (Matrix.stdBasis ℂ B B) (Matrix.stdBasis ℂ D D))).toLinearMap

noncomputable def DalyRemark41.kron {A B C D : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [Fintype C] [DecidableEq C] [Fintype D]
    (φ : MatrixMap A B) (ψ : MatrixMap C D) : MatrixMap (A × C) (B × D) :=
  DalyRemark41.kronTransport A B C D (TensorProduct.map φ ψ)

/-- Complete positivity tested by the identity on each auxiliary matrix algebra. -/
def DalyRemark41.IsCP {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (φ : MatrixMap A B) : Prop :=
  ∀ n : ℕ, ∀ ⦃X : Matrix (A × Fin n) (A × Fin n) ℂ⦄,
    X.PosSemidef →
      (DalyRemark41.kron φ (LinearMap.id : MatrixMap (Fin n) (Fin n)) X).PosSemidef

/-- Definition 3.1, the complex linear span of quantum channels. -/
noncomputable def DalyRemark41.SCPTP (d r : ℕ) : Submodule ℂ (MatrixMap (Fin d) (Fin r)) :=
  Submodule.span ℂ {φ | DalyRemark41.IsCP φ ∧ ∀ X, (φ X).trace = X.trace}

noncomputable def DalyRemark41.kronBilin {A B C D : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [Fintype C] [DecidableEq C] [Fintype D] :
    MatrixMap A B →ₗ[ℂ] MatrixMap C D →ₗ[ℂ] MatrixMap (A × C) (B × D) :=
  LinearMap.mk₂ ℂ DalyRemark41.kron
    (fun φ₁ φ₂ ψ => by simp only [DalyRemark41.kron, TensorProduct.map_add_left, map_add])
    (fun c φ ψ => by simp only [DalyRemark41.kron, TensorProduct.map_smul_left, map_smul])
    (fun φ ψ₁ ψ₂ => by simp only [DalyRemark41.kron, TensorProduct.map_add_right, map_add])
    (fun c φ ψ => by simp only [DalyRemark41.kron, TensorProduct.map_smul_right, map_smul])

/-- Remark 3.3, regard a tensor of maps as a map on the combined matrix algebras. -/
noncomputable def DalyRemark41.kronLift {A B C D : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [Fintype C] [DecidableEq C] [Fintype D] :
    MatrixMap A B ⊗[ℂ] MatrixMap C D →ₗ[ℂ] MatrixMap (A × C) (B × D) :=
  TensorProduct.lift DalyRemark41.kronBilin

open DalyRemark41 (SCPTP IsCP kronLift)

/-- Definition 3.4, the superchannel on the spans of quantum channels. -/
def DalyRemark41.IsQSC {d₁ r₁ d₂ r₂ : ℕ} (Γ : SCPTP d₁ r₁ →ₗ[ℂ] SCPTP d₂ r₂) : Prop :=
  (∀ φ : SCPTP d₁ r₁,
      (IsCP (φ : MatrixMap (Fin d₁) (Fin r₁)) ∧
        ∀ X, ((φ : MatrixMap (Fin d₁) (Fin r₁)) X).trace = X.trace) →
      (IsCP (Γ φ : MatrixMap (Fin d₂) (Fin r₂)) ∧
        ∀ X, ((Γ φ : MatrixMap (Fin d₂) (Fin r₂)) X).trace = X.trace)) ∧
  ∀ d₃ r₃ : ℕ, ∀ t : SCPTP d₁ r₁ ⊗[ℂ] SCPTP d₃ r₃,
    IsCP (kronLift (TensorProduct.map (SCPTP d₁ r₁).subtype (SCPTP d₃ r₃).subtype t)) →
    IsCP (kronLift (TensorProduct.map (SCPTP d₂ r₂).subtype (SCPTP d₃ r₃).subtype
      (TensorProduct.map Γ LinearMap.id t)))

/-- Remark 3.7, the superchannel on the full spaces of linear maps. -/
def DalyRemark41.IsQuantumSuperchannel {d₁ r₁ d₂ r₂ : ℕ}
    (S : MatrixMap (Fin d₁) (Fin r₁) →ₗ[ℂ] MatrixMap (Fin d₂) (Fin r₂)) : Prop :=
  (∀ φ : MatrixMap (Fin d₁) (Fin r₁), IsCP φ → IsCP (S φ)) ∧
  (∀ d r : ℕ, ∀ t : MatrixMap (Fin d₁) (Fin r₁) ⊗[ℂ] MatrixMap (Fin d) (Fin r),
    IsCP (kronLift t) → IsCP (kronLift (TensorProduct.map S LinearMap.id t))) ∧
  ∀ φ : MatrixMap (Fin d₁) (Fin r₁), (∀ X, (φ X).trace = X.trace) →
    ∀ X, (S φ X).trace = X.trace

def DalyRemark41.extensions {d₁ r₁ d₂ r₂ : ℕ} (Γ : SCPTP d₁ r₁ →ₗ[ℂ] SCPTP d₂ r₂) :
    Set (MatrixMap (Fin d₁) (Fin r₁) →ₗ[ℂ] MatrixMap (Fin d₂) (Fin r₂)) :=
  {S | DalyRemark41.IsQuantumSuperchannel S ∧
    ∀ φ : SCPTP d₁ r₁, S (φ : MatrixMap (Fin d₁) (Fin r₁)) =
      (Γ φ : MatrixMap (Fin d₂) (Fin r₂))}

/-- The input-first Choi matrix of a linear matrix map. -/
def DalyRemark41.choi {A B : Type*} [DecidableEq A] (L : MatrixMap A B) :
    Matrix (A × B) (A × B) ℂ :=
  fun p q => L (Matrix.single p.1 q.1 1) p.2 q.2

noncomputable def DalyRemark41.choiEquiv (A B : Type*) [Fintype A] [DecidableEq A] :
    MatrixMap A B ≃ₗ[ℂ] Matrix (A × B) (A × B) ℂ where
  toFun := DalyRemark41.choi
  map_add' L M := by ext p q; simp [DalyRemark41.choi]
  map_smul' c L := by ext p q; simp [DalyRemark41.choi]
  invFun X :=
    { toFun := fun Y => Matrix.of fun k l => ∑ i, ∑ j, Y i j * X (i, k) (j, l)
      map_add' Y Y' := by
        ext k l
        simp only [Matrix.of_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' c Y := by
        ext k l
        simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum, mul_assoc] }
  left_inv L := by
    ext Y k l
    show ∑ i, ∑ j, Y i j * L (Matrix.single i j 1) k l = L Y k l
    conv_rhs => rw [Matrix.matrix_eq_sum_single Y]
    simp only [map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h : Matrix.single i j (Y i j) = Y i j • Matrix.single i j (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [h, map_smul, Matrix.smul_apply, smul_eq_mul]
  right_inv X := by
    ext ⟨i, k⟩ ⟨j, l⟩
    show ∑ i', ∑ j', Matrix.single i j (1 : ℂ) i' j' * X (i', k) (j', l) = X (i, k) (j, l)
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [Ne.symm hj']
    · intro h; exact absurd (Finset.mem_univ j) h
    · intro i' _ hi'
      exact Finset.sum_eq_zero fun j' _ => by simp [Ne.symm hi']
    · intro h; exact absurd (Finset.mem_univ i) h

/-- In Choi coordinates the full superchannel is the composite R₂ ∘ S ∘ R₁⁻¹. -/
noncomputable def DalyRemark41.induced {d₁ r₁ d₂ r₂ : ℕ}
    (S : MatrixMap (Fin d₁) (Fin r₁) →ₗ[ℂ] MatrixMap (Fin d₂) (Fin r₂)) :
    MatrixMap (Fin d₁ × Fin r₁) (Fin d₂ × Fin r₂) :=
  (DalyRemark41.choiEquiv (Fin d₂) (Fin r₂)).toLinearMap ∘ₗ S ∘ₗ
    (DalyRemark41.choiEquiv (Fin d₁) (Fin r₁)).symm.toLinearMap

noncomputable def DalyRemark41.partialTraceRight {A B : Type*} [Fintype B]
    (joint : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  fun a c => ∑ b, joint (a, b) (c, b)

/-- Section 4, the rank after tracing out both channel output factors. -/
noncomputable def DalyRemark41.e {d₁ r₁ d₂ r₂ : ℕ}
    (S : MatrixMap (Fin d₁) (Fin r₁) →ₗ[ℂ] MatrixMap (Fin d₂) (Fin r₂)) : ℕ :=
  (DalyRemark41.partialTraceRight
    ((DalyRemark41.choi (DalyRemark41.induced S)).reindex
      (Equiv.prodProdProdComm (Fin d₁) (Fin r₁) (Fin d₂) (Fin r₂))
      (Equiv.prodProdProdComm (Fin d₁) (Fin r₁) (Fin d₂) (Fin r₂)))).rank

/-- Daly (2022), Remark 4.1, arXiv:2210.00370v1, p. 11. -/
def wishpool_target_prop : Prop :=
  ∀ d₁ r₁ d₂ r₂ : ℕ, 1 ≤ d₁ → 1 ≤ r₁ → 1 ≤ d₂ → 1 ≤ r₂ →
    ∀ Γ : SCPTP d₁ r₁ →ₗ[ℂ] SCPTP d₂ r₂, DalyRemark41.IsQSC Γ →
      ∀ S ∈ DalyRemark41.extensions Γ,
        (∀ G ∈ DalyRemark41.extensions Γ, DalyRemark41.e S ≤ DalyRemark41.e G) →
          S ∈ (DalyRemark41.extensions Γ).extremePoints ℝ
