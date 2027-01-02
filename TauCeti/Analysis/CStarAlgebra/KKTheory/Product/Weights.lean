/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.KKTheory.Product.Operator
import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.SigmaUnital
import TauCeti.Analysis.CStarAlgebra.KKTheory.TechnicalTheorem.Module
import TauCeti.Analysis.CStarAlgebra.Quotient
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# The weights of a product operator

For Kasparov cycles `c₁`, `c₂` and an odd `F₂`-connection `G`, Kasparov's
technical theorem gives even positive operators `M + N = 1` on `E₁ ⊗_D E₂` such that
`M^{1/4} (F₁ ⊗ 1) M^{1/4} + N^{1/4} G N^{1/4}` is a product operator
(Blackadar, Theorem 18.4.3).

## Main declarations

* `TauCeti.KasparovCycle.IsProductWeights`: the properties of the weights.
* `TauCeti.KasparovCycle.exists_isProductWeights`: the weights exist.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, Section 18.4.
-/

public section

open CStarModule MulOpposite TauCeti.AdjointableMap TauCeti.InteriorTensorProduct
open scoped CStarAlgebra ComplexOrder Pointwise

namespace TauCeti.KasparovCycle

variable {A D B E₁ E₂ : Type*} [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {γA : StarGrading A} {γD : StarGrading D} {γB : StarGrading B}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Dᵐᵒᵖ E₁] [CStarModule Dᵐᵒᵖ E₁]
  [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Bᵐᵒᵖ E₂] [CStarModule Bᵐᵒᵖ E₂]
  [CompleteSpace E₂]
  {c₁ : KasparovCycle γA γD.op E₁} {c₂ : KasparovCycle γD γB.op E₂}

variable (E₁ c₂) in
/-- The quotient map of the adjointable operators on `E₁ ⊗_D E₂` by the compact operators. -/
private noncomputable abbrev quotientMap :
    AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂) →⋆ₙₐ[ℂ]
      AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂) ⧸
        compactOperatorIdeal Bᵐᵒᵖ (ProductModule E₁ c₂) :=
  TwoSidedIdeal.Quotient.mkStarAlgHom _

variable (E₁ c₂) in
/-- The map `k ↦ k ⊗ 1`. -/
private noncomputable abbrev tensorHom :
    AdjointableMap Dᵐᵒᵖ E₁ E₁ →⋆ₐ[ℂ]
      AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂) :=
  rTensorStarAlgHom E₁ c₂.rep

omit [CompleteSpace E₁] [CompleteSpace E₂] in
private theorem quotientMap_eq_zero_iff
    {x : AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)} :
    quotientMap E₁ c₂ x = 0 ↔
      x ∈ compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂) := by
  rw [quotientMap, TwoSidedIdeal.Quotient.mkStarAlgHom_apply,
    TwoSidedIdeal.Quotient.eq_zero_iff_mem, mem_compactOperatorIdeal]

variable {G : AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)}

private theorem quotientMap_tensorHom_mul_connection
    (hG : IsConnection c₂.rep c₁.grading c₂.op G)
    {k : AdjointableMap Dᵐᵒᵖ E₁ E₁} (hk : k ∈ compactOperator Dᵐᵒᵖ E₁ E₁) :
    quotientMap E₁ c₂ (tensorHom E₁ c₂ k) * quotientMap E₁ c₂ G =
      quotientMap E₁ c₂ G *
        quotientMap E₁ c₂ (tensorHom E₁ c₂ (c₁.grading.operatorGrading k)) := by
  rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, quotientMap_eq_zero_iff]
  simpa only [rTensorStarAlgHom_apply] using hG.rTensor_mul_sub_mul_rTensor_mem_compactOperator hk

private theorem annihilates_commutator
    (hG : IsConnection c₂.rep c₁.grading c₂.op G)
    {k : AdjointableMap Dᵐᵒᵖ E₁ E₁} (hk : k ∈ compactOperator Dᵐᵒᵖ E₁ E₁) (a : A) :
    quotientMap E₁ c₂ (tensorHom E₁ c₂ k) * quotientMap E₁ c₂
      (G * productRepresentation c₁ c₂ a - productRepresentation c₁ c₂ (γA a) * G) = 0 := by
  have hρ (b : A) : productRepresentation c₁ c₂ b = tensorHom E₁ c₂ (c₁.rep b) := by
    rw [productRepresentation_apply, rTensorStarAlgHom_apply]
  have hγ : c₁.grading.operatorGrading (c₁.rep (γA a)) = c₁.rep a := by
    rw [StarGrading.isGradedHom_iff.mp c₁.isGradedHom_rep a,
      StarGrading.apply_apply]
  have hk' : k * c₁.rep (γA a) ∈ compactOperator Dᵐᵒᵖ E₁ E₁ :=
    comp_mem_compactOperator_right hk _
  have h₁ := quotientMap_tensorHom_mul_connection hG hk
  have h₂ := quotientMap_tensorHom_mul_connection hG hk'
  rw [map_mul c₁.grading.operatorGrading, hγ, map_mul (tensorHom E₁ c₂),
    map_mul (tensorHom E₁ c₂), map_mul (quotientMap E₁ c₂), map_mul (quotientMap E₁ c₂)] at h₂
  rw [hρ, hρ, map_sub, map_mul, map_mul, mul_sub, ← mul_assoc, ← mul_assoc, h₁, h₂, mul_assoc,
    sub_self]

private theorem annihilates_anticommutator
    (hG : IsConnection c₂.rep c₁.grading c₂.op G)
    {T : AdjointableMap Dᵐᵒᵖ E₁ E₁} (hodd : T ∈ c₁.grading.operatorGrading.odd)
    {k : AdjointableMap Dᵐᵒᵖ E₁ E₁} (hk : k ∈ compactOperator Dᵐᵒᵖ E₁ E₁) :
    quotientMap E₁ c₂ (tensorHom E₁ c₂ k) * quotientMap E₁ c₂
      (tensorHom E₁ c₂ T * G + G * tensorHom E₁ c₂ T) = 0 := by
  have hT : c₁.grading.operatorGrading T = -T := StarGrading.mem_odd.mp hodd
  have hk' : k * T ∈ compactOperator Dᵐᵒᵖ E₁ E₁ := comp_mem_compactOperator_right hk _
  have h₁ := quotientMap_tensorHom_mul_connection hG hk
  have h₂ := quotientMap_tensorHom_mul_connection hG hk'
  rw [map_mul c₁.grading.operatorGrading, hT, mul_neg, map_neg (tensorHom E₁ c₂),
    map_neg (quotientMap E₁ c₂), mul_neg, map_mul (tensorHom E₁ c₂),
    map_mul (tensorHom E₁ c₂), map_mul (quotientMap E₁ c₂), map_mul (quotientMap E₁ c₂)] at h₂
  rw [map_add, map_mul, map_mul, mul_add, ← mul_assoc, ← mul_assoc, h₁, h₂, mul_assoc,
    neg_add_cancel]

private theorem rankOne_annihilates_square
    (hG : IsConnection c₂.rep c₁.grading c₂.op G)
    (x z : E₁) :
    tensorHom E₁ c₂ (rankOne Dᵐᵒᵖ x z) * (G * G - 1) ∈
      compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂) := by
  set φ := c₂.rep
  set F₂ := c₂.op
  set Tx := tmulLeft φ x
  set Tz := tmulLeft φ z
  set Tz' := tmulLeft φ (c₁.grading z)
  have h₁ : F₂.comp Tz'.adjoint - Tz.adjoint.comp G ∈
      compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) E₂ := by
    have h := hG.comp_adjoint_tmulLeft_sub_mem_compactOperator (c₁.grading z)
    rwa [c₁.grading.apply_apply] at h
  have h₃ : F₂.comp Tz.adjoint - Tz'.adjoint.comp G ∈
      compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) E₂ :=
    hG.comp_adjoint_tmulLeft_sub_mem_compactOperator z
  obtain ⟨y, hy, -⟩ := CStarModule.existsUnique_inner_self_smul_eq (A := Dᵐᵒᵖ) z
  set d := unop (inner Dᵐᵒᵖ y y) with hd
  have hz : Tz = (tmulLeft φ y).comp (φ d) := by
    rw [← tmulLeft_op_smul, hd, op_unop, hy]
  have hzadj : Tz.adjoint = (φ (star d)).comp (tmulLeft φ y).adjoint := by
    rw [hz, adjoint_comp, map_star, star_eq_adjoint]
  have h₄ : (Tx.comp ((F₂ * F₂ - 1).comp Tz.adjoint)) ∈
      compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂) := by
    have h : (F₂ * F₂ - 1).comp Tz.adjoint =
        ((F₂ * F₂ - 1) * φ (star d)).comp (tmulLeft φ y).adjoint := by
      rw [hzadj]
      exact AdjointableMap.ext fun w ↦ by simp only [comp_apply, mul_apply_eq_comp]
    rw [h]
    exact comp_mem_compactOperator_left _
      (comp_mem_compactOperator_right (c₂.op_mul_self_sub_one_mul_rep_mem (star d)) _)
  have h : tensorHom E₁ c₂ (rankOne Dᵐᵒᵖ x z) * (G * G - 1) =
      Tx.comp ((F₂ * F₂ - 1).comp Tz.adjoint) -
        Tx.comp (F₂.comp (F₂.comp Tz.adjoint - Tz'.adjoint.comp G)) -
          Tx.comp ((F₂.comp Tz'.adjoint - Tz.adjoint.comp G).comp G) := by
    rw [rTensorStarAlgHom_apply, rTensor_rankOne]
    refine AdjointableMap.ext fun w ↦ ?_
    simp only [sub_apply, comp_apply, mul_apply_eq_comp, one_apply_eq_self, map_sub, Tx, Tz]
    abel
  rw [h]
  exact sub_mem (sub_mem h₄ (comp_mem_compactOperator_left _
    (comp_mem_compactOperator_left _ h₃))) (comp_mem_compactOperator_left _
      (comp_mem_compactOperator_right h₁ _))

private theorem annihilates_square
    (hG : IsConnection c₂.rep c₁.grading c₂.op G)
    {k : AdjointableMap Dᵐᵒᵖ E₁ E₁} (hk : k ∈ compactOperator Dᵐᵒᵖ E₁ E₁) :
    quotientMap E₁ c₂ (tensorHom E₁ c₂ k) * quotientMap E₁ c₂ (G * G - 1) = 0 := by
  rw [← map_mul, quotientMap_eq_zero_iff]
  let Φ : AdjointableMap Dᵐᵒᵖ E₁ E₁ →ₗ[ℂ]
      AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂) :=
    LinearMap.mulRight ℂ (G * G - 1) ∘ₗ (tensorHom E₁ c₂).toAlgHom.toLinearMap
  have hΦ : Continuous Φ := (map_continuous (tensorHom E₁ c₂)).mul continuous_const
  have hle : compactOperator Dᵐᵒᵖ E₁ E₁ ≤
      (compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)).comap Φ :=
    (compactOperator_le_iff (isClosed_compactOperator.preimage hΦ)).mpr fun x z ↦
      rankOne_annihilates_square hG x z
  exact hle hk

/-! ### The weights -/

private theorem mem_compactSub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [SMul Bᵐᵒᵖ X] [CStarModule Bᵐᵒᵖ X] [CompleteSpace X] {x : AdjointableMap Bᵐᵒᵖ X X} :
    x ∈ (compactOperatorIdeal Bᵐᵒᵖ X).toNonUnitalStarSubalgebra ↔
      x ∈ compactOperator Bᵐᵒᵖ X X :=
  (compactOperatorIdeal Bᵐᵒᵖ X).mem_toNonUnitalStarSubalgebra.trans mem_compactOperatorIdeal

private theorem mem_compactSub' {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [SMul Dᵐᵒᵖ X] [CStarModule Dᵐᵒᵖ X] [CompleteSpace X] {x : AdjointableMap Dᵐᵒᵖ X X} :
    x ∈ (compactOperatorIdeal Dᵐᵒᵖ X).toNonUnitalStarSubalgebra ↔
      x ∈ compactOperator Dᵐᵒᵖ X X :=
  (compactOperatorIdeal Dᵐᵒᵖ X).mem_toNonUnitalStarSubalgebra.trans mem_compactOperatorIdeal

section StrictlyPositive

variable {R X : Type*} [NonUnitalCStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [SMul R X] [CStarModule R X] [CompleteSpace X]

/-- A shortcut instance, which keeps instance search on compact operator ideals fast. -/
noncomputable local instance : NonUnitalCStarAlgebra (compactOperatorIdeal R X) :=
  TwoSidedIdeal.nonUnitalCStarAlgebra _

/-- The module-compact operators on a countably generated module, as a C⋆-subalgebra of the
adjointable operators, are σ-unital for every star order on them. -/
private theorem exists_isStrictlyPositive_compactOperatorSubalgebra
    [PartialOrder (compactOperatorIdeal R X).toNonUnitalStarSubalgebra]
    [StarOrderedRing (compactOperatorIdeal R X).toNonUnitalStarSubalgebra]
    (hX : IsCountablyGenerated R X) :
    ∃ k : (compactOperatorIdeal R X).toNonUnitalStarSubalgebra,
      TauCeti.CStarAlgebra.IsStrictlyPositive k := by
  obtain ⟨k, hk⟩ := hX.exists_isStrictlyPositive
  let e := (compactOperatorIdeal R X).toNonUnitalStarSubalgebraEquiv
  have he : Function.Surjective e.toNonUnitalStarAlgHom := fun y ↦
    ⟨e.symm y, e.apply_symm_apply y⟩
  exact ⟨_, hk.map e.toNonUnitalStarAlgHom he.denseRange⟩

end StrictlyPositive

variable (E₁ c₂) in
/-- The operators on `E₁ ⊗_D E₂` differing from `k ⊗ 1` by a compact operator, for a
module-compact `k` on `E₁`. -/
private noncomputable def leftSum :
    NonUnitalStarSubalgebra ℂ
      (AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)) where
  carrier := {x | ∃ k ∈ compactOperator Dᵐᵒᵖ E₁ E₁,
    x - tensorHom E₁ c₂ k ∈ compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)}
  add_mem' := fun {x y} ⟨k, hk, hx⟩ ⟨l, hl, hy⟩ ↦ ⟨k + l, add_mem hk hl, by
    rw [map_add, add_sub_add_comm]
    exact add_mem hx hy⟩
  zero_mem' := ⟨0, zero_mem _, by rw [map_zero, sub_zero]; exact zero_mem _⟩
  mul_mem' := fun {x y} ⟨k, _, hx⟩ ⟨l, hl, hy⟩ ↦
    ⟨k * l, comp_mem_compactOperator_left _ hl, by
      have h : x * y - tensorHom E₁ c₂ (k * l) =
          (x - tensorHom E₁ c₂ k) * y + tensorHom E₁ c₂ k * (y - tensorHom E₁ c₂ l) := by
        rw [map_mul, sub_mul, mul_sub, sub_add_sub_cancel]
      rw [h]
      exact add_mem (comp_mem_compactOperator_right hx _) (comp_mem_compactOperator_left _ hy)⟩
  smul_mem' := fun r x ⟨k, hk, hx⟩ ↦ ⟨r • k, Submodule.smul_mem _ r hk, by
    rw [map_smul, ← smul_sub]
    exact Submodule.smul_mem _ r hx⟩
  star_mem' := fun {x} ⟨k, hk, hx⟩ ↦ ⟨star k, adjoint_mem_compactOperator hk, by
    rw [map_star, ← star_sub]
    exact adjoint_mem_compactOperator hx⟩

variable (E₁ c₂) in
/-- The closure of `leftSum`. -/
private noncomputable def leftAlgebra :
    NonUnitalStarSubalgebra ℂ
      (AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)) :=
  (leftSum E₁ c₂).topologicalClosure

private instance isClosed_leftAlgebra : IsClosed (leftAlgebra E₁ c₂ : Set
    (AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂))) :=
  (leftSum E₁ c₂).isClosed_topologicalClosure

omit [CompleteSpace E₂] in
private theorem leftAlgebra_induction
    {s : Set (AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂))}
    (hs : IsClosed s) (h : ∀ x ∈ leftSum E₁ c₂, x ∈ s)
    {x : AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)}
    (hx : x ∈ leftAlgebra E₁ c₂) : x ∈ s :=
  closure_minimal h hs hx

omit [CompleteSpace E₂] in
private theorem tensorHom_mem_leftAlgebra {k : AdjointableMap Dᵐᵒᵖ E₁ E₁}
    (hk : k ∈ compactOperator Dᵐᵒᵖ E₁ E₁) : tensorHom E₁ c₂ k ∈ leftAlgebra E₁ c₂ :=
  (leftSum E₁ c₂).le_topologicalClosure ⟨k, hk, by rw [sub_self]; exact zero_mem _⟩

omit [CompleteSpace E₂] in
private theorem mem_leftAlgebra_of_mem_compactOperator
    {x : AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)}
    (hx : x ∈ compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)) :
    x ∈ leftAlgebra E₁ c₂ :=
  (leftSum E₁ c₂).le_topologicalClosure
    ⟨0, zero_mem _, by rw [map_zero, sub_zero]; exact hx⟩

private theorem exists_isStrictlyPositive_leftAlgebra (hE₁ : IsCountablyGenerated Dᵐᵒᵖ E₁)
    (hE₂ : IsCountablyGenerated Bᵐᵒᵖ E₂) :
    ∃ h : leftAlgebra E₁ c₂, TauCeti.CStarAlgebra.IsStrictlyPositive h := by
  let J₁ := (compactOperatorIdeal Dᵐᵒᵖ E₁).toNonUnitalStarSubalgebra
  let J := (compactOperatorIdeal Bᵐᵒᵖ (ProductModule E₁ c₂)).toNonUnitalStarSubalgebra
  let := CStarAlgebra.spectralOrder J₁
  have := CStarAlgebra.spectralOrderedRing J₁
  let := CStarAlgebra.spectralOrder J
  have := CStarAlgebra.spectralOrderedRing J
  let f : J₁ →⋆ₙₐ[ℂ] leftAlgebra E₁ c₂ :=
    ((NonUnitalStarAlgHom.ofClass (tensorHom E₁ c₂)).comp
      (NonUnitalStarSubalgebraClass.subtype J₁)).codRestrict (leftAlgebra E₁ c₂)
        fun k ↦ tensorHom_mem_leftAlgebra (mem_compactSub'.mp k.property)
  let g : J →⋆ₙₐ[ℂ] leftAlgebra E₁ c₂ :=
    (NonUnitalStarSubalgebraClass.subtype J).codRestrict (leftAlgebra E₁ c₂)
      fun x ↦ mem_leftAlgebra_of_mem_compactOperator (mem_compactSub.mp x.property)
  have : StarOrderedRing (leftAlgebra E₁ c₂) :=
    Subtype.starOrderedRing (𝕜 := ℂ) (leftAlgebra E₁ c₂)
  refine f.exists_isStrictlyPositive_of_dense_range_add g
    (exists_isStrictlyPositive_compactOperatorSubalgebra
      hE₁)
    (exists_isStrictlyPositive_compactOperatorSubalgebra (hE₁.interiorTensorProduct hE₂)) fun x ↦ ?_
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨y, ⟨k, hk, hy⟩, hxy⟩ := Metric.mem_closure_iff.mp x.property ε hε
  refine ⟨f ⟨k, mem_compactSub'.mpr hk⟩ + g ⟨y - tensorHom E₁ c₂ k, mem_compactSub.mpr hy⟩,
    ⟨(_, _), rfl⟩, ?_⟩
  have h : (f ⟨k, mem_compactSub'.mpr hk⟩ +
      g ⟨y - tensorHom E₁ c₂ k, mem_compactSub.mpr hy⟩ :
        leftAlgebra E₁ c₂).val = y := add_sub_cancel _ _
  rw [Subtype.dist_eq, h]
  exact hxy

omit [CompleteSpace E₂] in
private theorem operatorGrading_tensorHom (k : AdjointableMap Dᵐᵒᵖ E₁ E₁) :
    (productGrading c₁ c₂).operatorGrading (tensorHom E₁ c₂ k) =
      tensorHom E₁ c₂ (c₁.grading.operatorGrading k) := by
  rw [rTensorStarAlgHom_apply, rTensorStarAlgHom_apply, productGrading,
    operatorGrading_grading_rTensor]

omit [CompleteSpace E₂] in
private theorem operatorGrading_mem_leftAlgebra
    {x : AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)}
    (hx : x ∈ leftAlgebra E₁ c₂) :
    (productGrading c₁ c₂).operatorGrading x ∈ leftAlgebra E₁ c₂ := by
  set 𝒮 := (productGrading c₁ c₂).operatorGrading with h𝒮
  refine leftAlgebra_induction (s := 𝒮 ⁻¹' leftAlgebra E₁ c₂)
    (isClosed_leftAlgebra.preimage (map_continuous 𝒮.toStarAlgEquiv)) (fun y hy ↦ ?_) hx
  obtain ⟨k, hk, hy⟩ := hy
  refine (leftSum E₁ c₂).le_topologicalClosure
    ⟨_, c₁.grading.operatorGrading_mem_compactOperator hk, ?_⟩
  rw [← operatorGrading_tensorHom, ← h𝒮, ← map_sub, h𝒮]
  exact (productGrading c₁ c₂).operatorGrading_mem_compactOperator hy

omit [CompleteSpace E₂] in
/-- `d` graded-derives `leftAlgebra` if it does so on `leftSum`. -/
private theorem gradedDerives_leftAlgebra
    {d : AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)}
    (hd : d ∈ (productGrading c₁ c₂).operatorGrading.even ∧
        (∀ x ∈ leftSum E₁ c₂, d * x - x * d ∈ leftSum E₁ c₂) ∨
      d ∈ (productGrading c₁ c₂).operatorGrading.odd ∧
        ∀ x ∈ leftSum E₁ c₂,
          d * x - (productGrading c₁ c₂).operatorGrading x * d ∈ leftSum E₁ c₂) :
    (productGrading c₁ c₂).operatorGrading.GradedDerives (leftAlgebra E₁ c₂) d := by
  set 𝒮 := (productGrading c₁ c₂).operatorGrading
  have h𝒮 : Continuous 𝒮 := map_continuous 𝒮.toStarAlgEquiv
  refine StarGrading.gradedDerives_iff.mpr (hd.imp (fun h ↦ ⟨h.1, fun x hx ↦ ?_⟩)
    fun h ↦ ⟨h.1, fun x hx ↦ ?_⟩)
  · refine leftAlgebra_induction (s := (fun x ↦ d * x - x * d) ⁻¹' leftAlgebra E₁ c₂)
      (isClosed_leftAlgebra.preimage (by fun_prop)) (fun y hy ↦ ?_) hx
    exact (leftSum E₁ c₂).le_topologicalClosure (h.2 y hy)
  · refine leftAlgebra_induction (s := (fun x ↦ d * x - 𝒮 x * d) ⁻¹' leftAlgebra E₁ c₂)
      (isClosed_leftAlgebra.preimage (by fun_prop)) (fun y hy ↦ ?_) hx
    exact (leftSum E₁ c₂).le_topologicalClosure (h.2 y hy)

omit [CompleteSpace E₂] in
private theorem gradedDerives_tensorHom {T : AdjointableMap Dᵐᵒᵖ E₁ E₁}
    (hT : T ∈ c₁.grading.operatorGrading.even ∨ T ∈ c₁.grading.operatorGrading.odd) :
    (productGrading c₁ c₂).operatorGrading.GradedDerives (leftAlgebra E₁ c₂)
      (tensorHom E₁ c₂ T) := by
  refine gradedDerives_leftAlgebra (hT.imp (fun h ↦ ⟨?_, fun x hx ↦ ?_⟩)
    fun h ↦ ⟨?_, fun x hx ↦ ?_⟩)
  · rw [StarGrading.mem_even, operatorGrading_tensorHom, StarGrading.mem_even.mp h]
  · obtain ⟨k, hk, hx⟩ := hx
    refine ⟨T * k - k * T, sub_mem (comp_mem_compactOperator_left _ hk)
      (comp_mem_compactOperator_right hk _), ?_⟩
    have e : tensorHom E₁ c₂ T * x - x * tensorHom E₁ c₂ T -
          tensorHom E₁ c₂ (T * k - k * T) =
        tensorHom E₁ c₂ T * (x - tensorHom E₁ c₂ k) -
          (x - tensorHom E₁ c₂ k) * tensorHom E₁ c₂ T := by
      rw [map_sub, map_mul, map_mul]
      noncomm_ring
    rw [e]
    exact sub_mem (comp_mem_compactOperator_left _ hx) (comp_mem_compactOperator_right hx _)
  · rw [StarGrading.mem_odd, operatorGrading_tensorHom, StarGrading.mem_odd.mp h, map_neg]
  · obtain ⟨k, hk, hx⟩ := hx
    refine ⟨T * k - c₁.grading.operatorGrading k * T,
      sub_mem (comp_mem_compactOperator_left _ hk) (comp_mem_compactOperator_right
        (c₁.grading.operatorGrading_mem_compactOperator hk) _), ?_⟩
    have e : tensorHom E₁ c₂ T * x - (productGrading c₁ c₂).operatorGrading x *
          tensorHom E₁ c₂ T - tensorHom E₁ c₂ (T * k - c₁.grading.operatorGrading k * T) =
        tensorHom E₁ c₂ T * (x - tensorHom E₁ c₂ k) -
          (productGrading c₁ c₂).operatorGrading (x - tensorHom E₁ c₂ k) *
            tensorHom E₁ c₂ T := by
      rw [map_sub (productGrading c₁ c₂).operatorGrading, operatorGrading_tensorHom, map_sub,
        map_mul, map_mul]
      noncomm_ring
    rw [e]
    exact sub_mem (comp_mem_compactOperator_left _ hx) (comp_mem_compactOperator_right
      ((productGrading c₁ c₂).operatorGrading_mem_compactOperator hx) _)

private theorem gradedDerives_connection
    (hG : IsConnection c₂.rep c₁.grading c₂.op G)
    (hodd : G ∈ (productGrading c₁ c₂).operatorGrading.odd) :
    (productGrading c₁ c₂).operatorGrading.GradedDerives (leftAlgebra E₁ c₂) G := by
  refine gradedDerives_leftAlgebra (.inr ⟨hodd, fun x ⟨k, hk, hx⟩ ↦ ⟨0, zero_mem _, ?_⟩⟩)
  have h := hG.rTensor_mul_sub_mul_rTensor_mem_compactOperator
    (c₁.grading.operatorGrading_mem_compactOperator hk)
  rw [StarGrading.apply_apply, ← rTensorStarAlgHom_apply, ← rTensorStarAlgHom_apply] at h
  have e : G * x - (productGrading c₁ c₂).operatorGrading x * G - tensorHom E₁ c₂ 0 =
      G * (x - tensorHom E₁ c₂ k) -
        (productGrading c₁ c₂).operatorGrading (x - tensorHom E₁ c₂ k) * G -
        (tensorHom E₁ c₂ (c₁.grading.operatorGrading k) * G - G * tensorHom E₁ c₂ k) := by
    rw [map_sub (productGrading c₁ c₂).operatorGrading, operatorGrading_tensorHom, map_zero]
    noncomm_ring
  rw [e]
  exact sub_mem (sub_mem (comp_mem_compactOperator_left _ hx) (comp_mem_compactOperator_right
    ((productGrading c₁ c₂).operatorGrading_mem_compactOperator hx) _)) h

variable (E₁ c₂) in
/-- The operators which are annihilated, modulo compact operators, by every `k ⊗ 1`. -/
private noncomputable def annihilator :
    NonUnitalStarSubalgebra ℂ
      (AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)) where
  carrier := {y | ∀ k ∈ compactOperator Dᵐᵒᵖ E₁ E₁,
    tensorHom E₁ c₂ k * y ∈
        compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂) ∧
      y * tensorHom E₁ c₂ k ∈
        compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)}
  add_mem' hx hy k hk := by
    rw [mul_add, add_mul]
    exact ⟨add_mem (hx k hk).1 (hy k hk).1, add_mem (hx k hk).2 (hy k hk).2⟩
  zero_mem' k _ := by
    rw [mul_zero, zero_mul]
    exact ⟨zero_mem _, zero_mem _⟩
  mul_mem' {x y} hx hy k hk := by
    rw [← mul_assoc, mul_assoc x y]
    exact ⟨comp_mem_compactOperator_right (hx k hk).1 _,
      comp_mem_compactOperator_left _ (hy k hk).2⟩
  smul_mem' r x hx k hk := by
    rw [mul_smul_comm, smul_mul_assoc]
    exact ⟨Submodule.smul_mem _ r (hx k hk).1, Submodule.smul_mem _ r (hx k hk).2⟩
  star_mem' {x} hx k hk := by
    have h := hx (star k) (adjoint_mem_compactOperator hk)
    refine ⟨?_, ?_⟩
    · have e : tensorHom E₁ c₂ k * star x = star (x * tensorHom E₁ c₂ (star k)) := by
        rw [star_mul, ← map_star, star_star]
      rw [e]
      exact adjoint_mem_compactOperator h.2
    · have e : star x * tensorHom E₁ c₂ k = star (tensorHom E₁ c₂ (star k) * x) := by
        rw [star_mul, ← map_star, star_star]
      rw [e]
      exact adjoint_mem_compactOperator h.1

omit [CompleteSpace E₂] in
private theorem isClosed_annihilator : IsClosed (annihilator E₁ c₂ : Set
    (AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂))) := by
  change IsClosed {y | ∀ k ∈ compactOperator Dᵐᵒᵖ E₁ E₁, _ ∧ _}
  simp only [Set.ofPred_forall, Set.ofPred_and]
  exact isClosed_biInter fun k _ ↦
    (isClosed_compactOperator.preimage (continuous_const_mul _)).inter
      (isClosed_compactOperator.preimage (continuous_mul_const _))

omit [CompleteSpace E₂] in
private theorem mul_mem_of_mem_annihilator
    {x y : AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)}
    (hx : x ∈ leftAlgebra E₁ c₂) (hy : y ∈ annihilator E₁ c₂) :
    x * y ∈ compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂) := by
  refine leftAlgebra_induction (s := (· * y) ⁻¹'
    compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂))
    (isClosed_compactOperator.preimage (continuous_mul_const _)) (fun z ⟨k, hk, hz⟩ ↦ ?_) hx
  have e : z * y = tensorHom E₁ c₂ k * y + (z - tensorHom E₁ c₂ k) * y := by
    rw [sub_mul, add_sub_cancel]
  change z * y ∈ compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)
  rw [e]
  exact add_mem (hy k hk).1 (comp_mem_compactOperator_right hz _)

omit [CompleteSpace E₂] in
private theorem productRepresentation_eq_tensorHom (a : A) :
    productRepresentation c₁ c₂ a = tensorHom E₁ c₂ (c₁.rep a) := by
  rw [productRepresentation_apply, rTensorStarAlgHom_apply]

omit [CompleteSpace E₂] in
private theorem productLeftOperator_eq_tensorHom :
    productLeftOperator c₁ c₂ = tensorHom E₁ c₂ c₁.op := by
  rw [rTensorStarAlgHom_apply]
  rfl

omit [CompleteSpace E₂] in
private theorem mem_annihilator
    {y : AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)}
    (h : ∀ k ∈ compactOperator Dᵐᵒᵖ E₁ E₁,
      quotientMap E₁ c₂ (tensorHom E₁ c₂ k) * quotientMap E₁ c₂ y = 0)
    (h' : ∀ k ∈ compactOperator Dᵐᵒᵖ E₁ E₁,
      quotientMap E₁ c₂ (tensorHom E₁ c₂ k) * quotientMap E₁ c₂ (star y) = 0) :
    y ∈ annihilator E₁ c₂ := fun k hk ↦ by
  have key (z : AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂))
      (k : AdjointableMap Dᵐᵒᵖ E₁ E₁)
      (hz : quotientMap E₁ c₂ (tensorHom E₁ c₂ k) * quotientMap E₁ c₂ z = 0) :
      tensorHom E₁ c₂ k * z ∈
        compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂) := by
    rwa [← quotientMap_eq_zero_iff, map_mul]
  refine ⟨key y k (h k hk), ?_⟩
  have e : y * tensorHom E₁ c₂ k = star (tensorHom E₁ c₂ (star k) * star y) := by
    rw [star_mul, ← map_star, star_star, star_star]
  rw [e]
  exact adjoint_mem_compactOperator (key _ _ (h' _ (adjoint_mem_compactOperator hk)))

omit [CompleteSpace E₁] in
/-- The adjoint of an `F₂`-connection is again an `F₂`-connection, since `F₂` is locally
self-adjoint. -/
private theorem isConnection_adjoint
    (hG : IsConnection c₂.rep c₁.grading c₂.op G) :
    IsConnection c₂.rep c₁.grading c₂.op (star G) := by
  rw [star_eq_adjoint]
  refine hG.adjoint.of_sub_mul_mem_of_mul_sub_mem (fun d ↦ ?_) fun d ↦ ?_
  · have e : (c₂.op - c₂.op.adjoint) * c₂.rep d ∈
        compactOperator Bᵐᵒᵖ E₂ E₂ := by
      rw [← star_eq_adjoint]
      exact c₂.op_sub_star_mul_rep_mem d
    exact e
  · have h := adjoint_mem_compactOperator (c₂.op_sub_star_mul_rep_mem (star d))
    have e : c₂.rep d * (c₂.op - c₂.op.adjoint) =
        -((c₂.op - star c₂.op) * c₂.rep (star d)).adjoint := by
      rw [← star_eq_adjoint, ← star_eq_adjoint, star_mul, ← map_star c₂.rep,
        star_star, star_sub, star_star, ← mul_neg, neg_sub]
    exact e ▸ neg_mem h

private theorem commutator_mem_annihilator
    (hG : IsConnection c₂.rep c₁.grading c₂.op G) (a : A) :
    G * productRepresentation c₁ c₂ a - productRepresentation c₁ c₂ (γA a) * G ∈
      annihilator E₁ c₂ := by
  refine mem_annihilator (fun k hk ↦ annihilates_commutator hG hk a) fun k hk ↦ ?_
  have e : star (G * productRepresentation c₁ c₂ a - productRepresentation c₁ c₂ (γA a) * G) =
      -(star G * productRepresentation c₁ c₂ (γA (star a)) -
        productRepresentation c₁ c₂ (γA (γA (star a))) * star G) := by
    simp only [star_sub, star_mul, ← map_star, γA.apply_apply, neg_sub]
  rw [e, map_neg, mul_neg, annihilates_commutator (isConnection_adjoint hG) hk, neg_zero]

/-- The weights of a product operator: even positive operators `M + N = 1` on `E₁ ⊗_D E₂`, where
`M` annihilates `k ⊗ 1` and `N` annihilates the defects of the connection `G` modulo compact
operators, and `M` commutes with `F₁ ⊗ 1`, `G` and the representation modulo compact operators. -/
structure IsProductWeights (G M N : AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂)
    (ProductModule E₁ c₂)) : Prop where
  /-- `M` is even. -/
  even_left : M ∈ (productGrading c₁ c₂).operatorGrading.even
  /-- `N` is even. -/
  even_right : N ∈ (productGrading c₁ c₂).operatorGrading.even
  /-- `M` is positive. -/
  nonneg_left : 0 ≤ M
  /-- `N` is positive. -/
  nonneg_right : 0 ≤ N
  /-- `M + N = 1`. -/
  add_eq_one : M + N = 1
  /-- `M (k ⊗ 1)` is compact. -/
  left : ∀ k ∈ compactOperator Dᵐᵒᵖ E₁ E₁, M * rTensor c₂.rep k ∈
    compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)
  /-- `N` annihilates the graded commutators of `G` with the representation. -/
  commutator : ∀ a, N * (G * productRepresentation c₁ c₂ a -
      productRepresentation c₁ c₂ (γA a) * G) ∈
    compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)
  /-- `N (G² - 1)` is compact. -/
  square : N * (G * G - 1) ∈
    compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)
  /-- `N` annihilates the graded commutator of `F₁ ⊗ 1` and `G`. -/
  anticommutator : N * (productLeftOperator c₁ c₂ * G + G * productLeftOperator c₁ c₂) ∈
    compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)
  /-- `M` commutes with `F₁ ⊗ 1` modulo compact operators. -/
  comm_leftOperator : M * productLeftOperator c₁ c₂ - productLeftOperator c₁ c₂ * M ∈
    compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)
  /-- `M` commutes with `G` modulo compact operators. -/
  comm_connection : M * G - G * M ∈
    compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)
  /-- `M` commutes with the representation modulo compact operators. -/
  comm_representation : ∀ a,
    M * productRepresentation c₁ c₂ a - productRepresentation c₁ c₂ a * M ∈
      compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)

omit [CompleteSpace E₂] in
private theorem continuous_productRepresentation :
    Continuous (productRepresentation c₁ c₂) :=
  AddMonoidHomClass.continuous_of_bound (productRepresentation c₁ c₂) 1 fun a ↦ by
    rw [one_mul, productRepresentation_apply]
    exact (norm_rTensor_le _).trans (NonUnitalStarAlgHom.norm_apply_le c₁.rep a)

variable (c₁ c₂) in
/-- The defects of the connection `G` which `N` has to annihilate. -/
private noncomputable def defects
    (G : AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂))
    (s : Set A) : Set (AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)) :=
  {G * G - 1, productLeftOperator c₁ c₂ * G + G * productLeftOperator c₁ c₂} ∪
    (fun a ↦ G * productRepresentation c₁ c₂ a - productRepresentation c₁ c₂ (γA a) * G) '' s

private theorem defects_subset_annihilator
    (hG : IsConnection c₂.rep c₁.grading c₂.op G) (s : Set A) :
    defects c₁ c₂ G s ⊆ annihilator E₁ c₂ := by
  have hG' := isConnection_adjoint hG
  rintro y ((rfl | rfl) | ⟨a, -, rfl⟩)
  · have e : star (G * G - 1) = star G * star G - 1 := by rw [star_sub, star_mul, star_one]
    exact mem_annihilator (fun k hk ↦ annihilates_square hG hk) fun k hk ↦
      e ▸ annihilates_square hG' hk
  · have hodd : star c₁.op ∈ c₁.grading.operatorGrading.odd :=
      StarGrading.mem_odd.mpr (by
        rw [map_star, StarGrading.mem_odd.mp c₁.op_mem_odd, star_neg])
    have e : star (productLeftOperator c₁ c₂ * G + G * productLeftOperator c₁ c₂) =
        tensorHom E₁ c₂ (star c₁.op) * star G +
          star G * tensorHom E₁ c₂ (star c₁.op) := by
      rw [map_star, ← productLeftOperator_eq_tensorHom, star_add, star_mul, star_mul, add_comm]
    refine mem_annihilator (fun k hk ↦ ?_) fun k hk ↦
      e ▸ annihilates_anticommutator hG' hodd hk
    rw [productLeftOperator_eq_tensorHom]
    exact annihilates_anticommutator hG c₁.op_mem_odd hk
  · exact commutator_mem_annihilator hG a

variable (c₁ c₂) in
/-- The operators with which `M` has to commute. -/
private noncomputable def derivationSet
    (G : AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)) :
    Set (AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)) :=
  {productLeftOperator c₁ c₂, G} ∪
    (productRepresentation c₁ c₂ '' γA.even ∪ productRepresentation c₁ c₂ '' γA.odd)

omit [CompleteSpace E₂] in
private theorem isSeparable_derivationSet [TopologicalSpace.SeparableSpace A]
    (G : AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)) :
    TopologicalSpace.IsSeparable (derivationSet c₁ c₂ G) :=
  (Set.toFinite _).countable.isSeparable.union
    ((TopologicalSpace.isSeparable_range continuous_productRepresentation).mono
      (Set.union_subset (Set.image_subset_range _ _) (Set.image_subset_range _ _)))

private theorem gradedDerives_derivationSet
    (hG : IsConnection c₂.rep c₁.grading c₂.op G)
    (hodd : G ∈ (productGrading c₁ c₂).operatorGrading.odd) :
    ∀ d ∈ derivationSet c₁ c₂ G,
      (productGrading c₁ c₂).operatorGrading.GradedDerives (leftAlgebra E₁ c₂) d := by
  have hφ (a : A) : c₁.rep (γA a) =
      c₁.grading.operatorGrading (c₁.rep a) :=
    StarGrading.isGradedHom_iff.mp c₁.isGradedHom_rep a
  rintro d ((rfl | rfl) | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
  · exact productLeftOperator_eq_tensorHom (c₁ := c₁) (c₂ := c₂) ▸
      gradedDerives_tensorHom (c₂ := c₂) (.inr c₁.op_mem_odd)
  · exact gradedDerives_connection hG hodd
  · refine productRepresentation_eq_tensorHom (c₁ := c₁) (c₂ := c₂) a ▸
      gradedDerives_tensorHom (c₂ := c₂) (.inl (StarGrading.mem_even.mpr ?_))
    change c₁.grading.operatorGrading (c₁.rep a) = c₁.rep a
    rw [← hφ, StarGrading.mem_even.mp ha]
  · refine productRepresentation_eq_tensorHom (c₁ := c₁) (c₂ := c₂) a ▸
      gradedDerives_tensorHom (c₂ := c₂) (.inr (StarGrading.mem_odd.mpr ?_))
    change c₁.grading.operatorGrading (c₁.rep a) = -c₁.rep a
    rw [← hφ, StarGrading.mem_odd.mp ha, map_neg]

omit [CompleteSpace E₂] in
private theorem commutator_mem_of_forall_homogeneous
    {M : AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)}
    (h : ∀ d ∈ derivationSet c₁ c₂ G, M * d - d * M ∈
      compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)) (a : A) :
    M * productRepresentation c₁ c₂ a - productRepresentation c₁ c₂ a * M ∈
      compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂) := by
  set ρ := productRepresentation c₁ c₂
  have h' (b : A) (hb : b ∈ γA.even ∨ b ∈ γA.odd) : M * ρ b - ρ b * M ∈
      compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂) :=
    h _ (.inr (hb.imp (fun hb ↦ ⟨b, hb, rfl⟩) fun hb ↦ ⟨b, hb, rfl⟩))
  have e : M * ρ a - ρ a * M =
      (M * ρ (γA.evenPart a) - ρ (γA.evenPart a) * M) +
        (M * ρ (γA.oddPart a) - ρ (γA.oddPart a) * M) := by
    conv_lhs => rw [← γA.evenPart_add_oddPart a, map_add]
    noncomm_ring
  rw [e]
  exact add_mem (h' _ (.inl (γA.evenPart_mem_even a))) (h' _ (.inr (γA.oddPart_mem_odd a)))

/-- **Weights for a product operator** exist for separable `A` and an odd `F₂`-connection `G`.
Moreover `N` can be chosen to annihilate
countably many further operators annihilated by every `k ⊗ 1`, and `M` to commute modulo compact
operators with countably many further odd `F₂`-connections. -/
theorem exists_isProductWeights [TopologicalSpace.SeparableSpace A]
    (hG : IsConnection c₂.rep c₁.grading c₂.op G)
    (hodd : G ∈ (productGrading c₁ c₂).operatorGrading.odd)
    {Z Δ : Set (AdjointableMap Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂))}
    (hZ : Z.Countable)
    (hZK : ∀ z ∈ Z, ∀ k ∈ compactOperator Dᵐᵒᵖ E₁ E₁,
      rTensor c₂.rep k * z ∈
          compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂) ∧
        z * rTensor c₂.rep k ∈
          compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂))
    (hΔ : Δ.Countable)
    (hΔc : ∀ d ∈ Δ, IsConnection c₂.rep c₁.grading c₂.op d ∧
      d ∈ (productGrading c₁ c₂).operatorGrading.odd) :
    ∃ M N, IsProductWeights (c₁ := c₁) (c₂ := c₂) G M N ∧
      (∀ z ∈ Z, N * z ∈
        compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)) ∧
      ∀ d ∈ Δ, M * d - d * M ∈
        compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂) := by
  obtain ⟨s, hs, hsd⟩ := TopologicalSpace.exists_countable_dense A
  set Y := defects c₁ c₂ G s ∪ Z
  set A₂ := (NonUnitalStarAlgebra.adjoin ℂ Y).topologicalClosure
  have hYann : Y ⊆ annihilator E₁ c₂ :=
    Set.union_subset (defects_subset_annihilator hG s) fun z hz k hk ↦ by
      rw [rTensorStarAlgHom_apply (φ := c₂.rep) k]
      exact hZK z hz k hk
  have hA₂ann : A₂ ≤ annihilator E₁ c₂ :=
    NonUnitalStarSubalgebra.topologicalClosure_minimal _
      (NonUnitalStarAlgebra.adjoin_le hYann) isClosed_annihilator
  have hYA₂ : Y ⊆ A₂ := (NonUnitalStarAlgebra.subset_adjoin ℂ Y).trans
    (NonUnitalStarAlgebra.adjoin ℂ Y).le_topologicalClosure
  have hYc : Y.Countable := (((Set.toFinite _).countable).union (hs.image _)).union hZ
  obtain ⟨M, N, hMe, hNe, hM, hN, hMN, hMA, hNA, hMd⟩ :=
    (productGrading c₁ c₂).exists_add_eq_one_of_gradedDerives
      (c₁.isCountablyGenerated.interiorTensorProduct c₂.isCountablyGenerated)
      (leftAlgebra E₁ c₂) A₂
      (exists_isStrictlyPositive_leftAlgebra c₁.isCountablyGenerated c₂.isCountablyGenerated)
      hYc.isSeparable.exists_isStrictlyPositive_topologicalClosure_adjoin
      (fun x hx ↦ operatorGrading_mem_leftAlgebra hx)
      (fun x hx y hy ↦ mul_mem_of_mem_annihilator hx (hA₂ann hy))
      (Δ := derivationSet c₁ c₂ G ∪ Δ) ((isSeparable_derivationSet G).union hΔ.isSeparable)
      fun d hd ↦ hd.elim (gradedDerives_derivationSet hG hodd d)
        fun hd ↦ gradedDerives_connection (hΔc d hd).1 (hΔc d hd).2
  have hNY (y) (hy : y ∈ defects c₁ c₂ G s) := hNA y (hYA₂ (.inl hy))
  have hMG (d) (hd : d ∈ derivationSet c₁ c₂ G) := hMd d (.inl hd)
  refine ⟨M, N, ⟨hMe, hNe, hM, hN, hMN, fun k hk ↦
    hMA _ (rTensorStarAlgHom_apply (φ := c₂.rep) k ▸ tensorHom_mem_leftAlgebra hk),
    fun a ↦ ?_, hNY _ (.inl (.inl rfl)), hNY _ (.inl (.inr rfl)), hMG _ (.inl (.inl rfl)),
    hMG _ (.inl (.inr rfl)), commutator_mem_of_forall_homogeneous hMG⟩,
    fun z hz ↦ hNA z (hYA₂ (.inr hz)), fun d hd ↦ hMd d (.inr hd)⟩
  have hc : IsClosed {a | N * (G * productRepresentation c₁ c₂ a -
      productRepresentation c₁ c₂ (γA a) * G) ∈
        compactOperator Bᵐᵒᵖ (ProductModule E₁ c₂) (ProductModule E₁ c₂)} := by
    have hρ := continuous_productRepresentation (c₁ := c₁) (c₂ := c₂)
    have hγ : Continuous γA := map_continuous γA.toStarAlgEquiv
    exact isClosed_compactOperator.preimage (by fun_prop)
  exact closure_minimal (fun a ha ↦ hNY _ (.inr ⟨a, ha, rfl⟩)) hc (hsd a)

end TauCeti.KasparovCycle
