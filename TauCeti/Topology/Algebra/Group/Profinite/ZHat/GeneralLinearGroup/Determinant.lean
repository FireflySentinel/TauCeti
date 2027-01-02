/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.GeneralLinearGroup.Level
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.Topology.Algebra.Group.OpenNormalSubgroup

/-!
# The determinant of an open subgroup of `GL ι ℤ̂`

The determinant `det : GL ι ℤ̂ →* ℤ̂ˣ` is continuous and, for nonempty `ι`, surjective
(`Matrix.GeneralLinearGroup.continuous_det`, `Matrix.GeneralLinearGroup.det_surjective`), and it
commutes with the reductions modulo `n` (`Matrix.GeneralLinearGroup.map_det`). This file studies
the image `det H ≤ ℤ̂ˣ` of an open subgroup `H` of `GL ι ℤ̂`, for nonempty `ι`. Write `U(n)` for
the units congruent to `1` modulo `n`, the kernel of reduction `ℤ̂ˣ → (ZMod n)ˣ`.

* **The determinant of `Γ(n)` is `U(n)`:** a unit `a ≡ 1 mod n` is the determinant of the diagonal
  matrix `diag(a, 1, …, 1)`, which lies in the principal congruence subgroup `Γ(n)`
  (`Matrix.GeneralLinearGroup.map_det_ker_map` for reduction modulo `n`). Reading
  `Γ(m) ⊔ Γ(n) = Γ(gcd m n)` in `GL₁(ℤ̂)` through the determinant gives
  `U(m) ⊔ U(n) = U(gcd m n)`.
* **The determinant image.** If `Γ(N) ≤ H`, then `U(N) ≤ det H`. So `det H` is open, it is the full
  preimage of its image in `(ZMod N)ˣ`, which is the determinant image of the reduction of `H` in
  `GL ι (ZMod N)` (`Subgroup.map_det_map_generalLinearGroupMap`), and its index in `ℤ̂ˣ` is the
  index of that finite determinant image.
* **Full determinant.** `H` has **full determinant** (`OpenSubgroup.IsFullDet`) when `det H = ℤ̂ˣ`,
  equivalently when `H` and `SL(ι, ℤ̂) = ker det` generate `GL ι ℤ̂`, equivalently when the
  reduction of `H` modulo any `N` with `Γ(N) ≤ H` has determinant image all of `(ZMod N)ˣ`. For
  `ι = Fin 2` these are the open subgroups `H ≤ GL₂(ℤ̂)` whose modular curves `X_H` are
  geometrically connected over `ℚ`.
* **The determinant level.** The **determinant level** of `H` (`OpenSubgroup.detLevel`) is the
  least `M` with `U(M) ≤ det H`. Since `det Γ(M) = U(M)`, it is the level of the open subgroup
  `det⁻¹ (det H)`, so the `M` with `U(M) ≤ det H` are exactly its multiples. It divides the level
  of `H`, and it is `1` exactly when `H` has full determinant.

The determinant image, full determinant and the determinant level are invariant under conjugation,
since `ℤ̂ˣ` is commutative (`Subgroup.map_det_comap_conj`). For the principal congruence subgroups:
`Γ(n)` has full determinant exactly when `n ≤ 2`, and its determinant level is `n`, except that
`Γ(2m)` has determinant level `m` for odd `m` (every unit of `ℤ̂` is odd), so the determinant level
can be smaller than the level.

## Main definitions

* `OpenSubgroup.IsFullDet H`: the open subgroup `H` of `GL ι ℤ̂` has determinant image `ℤ̂ˣ`.
* `OpenSubgroup.detLevel H`: the least `M : ℕ+` such that `det H` contains every unit congruent to
  `1` modulo `M`.

## Main results

* `TauCeti.zHat.map_det_congruenceSubgroup`: `det Γ(n) = U(n)`.
* `TauCeti.zHat.ker_unitsMap_toZMod_sup_ker_unitsMap_toZMod`: `U(m) ⊔ U(n) = U(gcd m n)`.
* `OpenSubgroup.isOpen_map_det`: the determinant image of an open subgroup is open.
* `TauCeti.zHat.comap_map_unitsMap_toZMod_map_det`,
  `TauCeti.zHat.index_map_det_map_generalLinearGroupMap_toZMod`: if `Γ(N) ≤ H`, then `det H` is the
  preimage of the determinant image of the reduction of `H` modulo `N`, with the same index.
* `OpenSubgroup.isFullDet_iff_map_det_map_generalLinearGroupMap_toZMod_eq_top`,
  `OpenSubgroup.isFullDet_iff_sup_ker_det_eq_top`: full determinant at a finite level, and as
  `H ⊔ SL(ι, ℤ̂) = GL ι ℤ̂`.
* `OpenSubgroup.ker_unitsMap_toZMod_le_map_det_iff_detLevel_dvd`: `U(M) ≤ det H` exactly when the
  determinant level divides `M`.
* `OpenSubgroup.detLevel_dvd_level`, `OpenSubgroup.detLevel_eq_one_iff`,
  `OpenSubgroup.detLevel_comap_conj`: the determinant level divides the level, is `1` exactly for
  full determinant, and is invariant under conjugation.
* `TauCeti.zHat.isFullDet_congruenceSubgroup_iff`,
  `TauCeti.zHat.detLevel_congruenceSubgroup_of_mod_four_ne_two`,
  `TauCeti.zHat.detLevel_congruenceSubgroup_two_mul_of_odd`: the determinant of `Γ(n)`.

## References

* J. Rouse, A. V. Sutherland, D. Zureick-Brown, *ℓ-adic images of Galois for elliptic curves over
  ℚ*, Forum Math. Sigma 10 (2022), §2, where the open subgroups of `GL₂(ℤ̂)` with full
  determinant are those whose modular curves are geometrically connected over `ℚ`.
* D. Zywina, *On the possible images of the mod ℓ representations associated to elliptic curves
  over ℚ*, arXiv:1508.07660, §1.
-/

public section

open Matrix TauCeti TauCeti.zHat

universe u

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace TauCeti.zHat

/-! ### The determinant of the principal congruence subgroups -/

variable (ι) in
/-- **The determinant maps `Γ(n)` onto the units congruent to `1` modulo `n`.** This is
`Matrix.GeneralLinearGroup.map_det_ker_map` for reduction modulo `n`: a unit `a` with
`a ≡ 1 mod n` is the determinant of the diagonal matrix `diag(a, 1, …, 1)`, which lies in
`Γ(n)`. -/
@[simp]
theorem map_det_congruenceSubgroup [Nonempty ι] (n : ℕ+) :
    (congruenceSubgroup.{u} ι n).toSubgroup.map GeneralLinearGroup.det =
      (Units.map (toZMod.{u} n : Additive zHat.{u} →* ZMod n)).ker := by
  rw [← ker_generalLinearGroupMap_toZMod, GeneralLinearGroup.map_det_ker_map]

/-- **`U(m) ⊔ U(n) = U(gcd m n)`:** a unit congruent to `1` modulo `gcd m n` is the product of a
unit congruent to `1` modulo `m` and one congruent to `1` modulo `n`. This is the determinant of
`Γ(m) ⊔ Γ(n) = Γ(gcd m n)` in `GL₁(ℤ̂)`. -/
theorem ker_unitsMap_toZMod_sup_ker_unitsMap_toZMod (m n : ℕ+) :
    (Units.map (toZMod.{u} m : Additive zHat.{u} →* ZMod m)).ker ⊔
        (Units.map (toZMod.{u} n : Additive zHat.{u} →* ZMod n)).ker =
      (Units.map (toZMod.{u} (m.gcd n) : Additive zHat.{u} →* ZMod (m.gcd n))).ker := by
  rw [← map_det_congruenceSubgroup.{u} (Fin 1), ← map_det_congruenceSubgroup.{u} (Fin 1),
    ← map_det_congruenceSubgroup.{u} (Fin 1), ← Subgroup.map_sup,
    ← OpenNormalSubgroup.toSubgroup_sup, congruenceSubgroup_sup_congruenceSubgroup]

/-! ### The determinant image of a subgroup at a finite level -/

variable [Nonempty ι]

/-- A subgroup containing `Γ(N)` has determinant image containing every unit congruent to `1`
modulo `N`. -/
theorem ker_unitsMap_toZMod_le_map_det {H : Subgroup (GL ι (Additive zHat.{u}))} {N : ℕ+}
    (h : (congruenceSubgroup.{u} ι N).toSubgroup ≤ H) :
    (Units.map (toZMod.{u} N : Additive zHat.{u} →* ZMod N)).ker ≤
      H.map GeneralLinearGroup.det :=
  map_det_congruenceSubgroup ι N ▸ Subgroup.map_mono h

/-- **The determinant image is the preimage of its image modulo `N`.** If `Γ(N) ≤ H`, a unit lies
in `det H` exactly when its reduction modulo `N` lies in the determinant image of the reduction
of `H` modulo `N`. -/
theorem comap_map_unitsMap_toZMod_map_det {H : Subgroup (GL ι (Additive zHat.{u}))} {N : ℕ+}
    (h : (congruenceSubgroup.{u} ι N).toSubgroup ≤ H) :
    ((H.map (GeneralLinearGroup.map (toZMod N))).map GeneralLinearGroup.det).comap
        (Units.map (toZMod.{u} N : Additive zHat.{u} →* ZMod N)) =
      H.map GeneralLinearGroup.det := by
  rw [Subgroup.map_det_map_generalLinearGroupMap, Subgroup.comap_map_eq, sup_eq_left]
  exact ker_unitsMap_toZMod_le_map_det h

/-- **The index of the determinant image at a finite level.** If `Γ(N) ≤ H`, the index of `det H`
in `ℤ̂ˣ` is the index in `(ZMod N)ˣ` of the determinant image of the reduction of `H`
modulo `N`. -/
theorem index_map_det_map_generalLinearGroupMap_toZMod {H : Subgroup (GL ι (Additive zHat.{u}))}
    {N : ℕ+} (h : (congruenceSubgroup.{u} ι N).toSubgroup ≤ H) :
    ((H.map (GeneralLinearGroup.map (toZMod N))).map GeneralLinearGroup.det).index =
      (H.map GeneralLinearGroup.det).index := by
  rw [Subgroup.map_det_map_generalLinearGroupMap]
  exact Subgroup.index_map_eq _ (unitsMap_toZMod_surjective N) (ker_unitsMap_toZMod_le_map_det h)

/-- The determinant image of the preimage of a subgroup `K` of `GL ι (ZMod N)` is the preimage of
the determinant image of `K`. -/
@[simp]
theorem map_det_openSubgroupOfZMod (N : ℕ+) (K : Subgroup (GL ι (ZMod N))) :
    (openSubgroupOfZMod.{u} N K : Subgroup (GL ι (Additive zHat.{u}))).map
        GeneralLinearGroup.det =
      (K.map GeneralLinearGroup.det).comap
        (Units.map (toZMod.{u} N : Additive zHat.{u} →* ZMod N)) := by
  rw [← comap_map_unitsMap_toZMod_map_det (congruenceSubgroup_le_openSubgroupOfZMod N K),
    map_openSubgroupOfZMod]

end TauCeti.zHat

namespace OpenSubgroup

/-! ### Full determinant -/

/-- An open subgroup `H` of `GL ι ℤ̂` has **full determinant** when its determinant image is all
of `ℤ̂ˣ`. For `ι = Fin 2` these are the open subgroups of `GL₂(ℤ̂)` whose modular curves are
geometrically connected over `ℚ`. At any finite level `N` with `Γ(N) ≤ H` this can be read off
the reduction of `H` modulo `N`
(`OpenSubgroup.isFullDet_iff_map_det_map_generalLinearGroupMap_toZMod_eq_top`). -/
def IsFullDet (H : OpenSubgroup (GL ι (Additive zHat.{u}))) : Prop :=
  H.toSubgroup.map GeneralLinearGroup.det = ⊤

/-- `H` has full determinant exactly when its determinant image is `⊤`. -/
theorem isFullDet_iff {H : OpenSubgroup (GL ι (Additive zHat.{u}))} :
    H.IsFullDet ↔ H.toSubgroup.map GeneralLinearGroup.det = ⊤ :=
  Iff.rfl

/-- An open subgroup containing one with full determinant has full determinant. -/
theorem IsFullDet.mono {H K : OpenSubgroup (GL ι (Additive zHat.{u}))} (hH : H.IsFullDet)
    (hHK : H ≤ K) : K.IsFullDet :=
  top_le_iff.mp (hH ▸ Subgroup.map_mono (OpenSubgroup.toSubgroup_le.mpr hHK))

/-- **Full determinant is invariant under conjugation.** -/
@[simp]
theorem isFullDet_comap_conj_iff {H : OpenSubgroup (GL ι (Additive zHat.{u}))}
    {g : GL ι (Additive zHat.{u})} :
    (H.comap (MulAut.conj g : GL ι (Additive zHat.{u}) →* GL ι (Additive zHat.{u}))
      (IsTopologicalGroup.continuous_conj g)).IsFullDet ↔ H.IsFullDet := by
  rw [isFullDet_iff, isFullDet_iff, toSubgroup_comap H _ (IsTopologicalGroup.continuous_conj g),
    Subgroup.map_det_comap_conj]

variable [Nonempty ι]

/-- The whole group has full determinant, since the determinant is surjective. -/
@[simp]
theorem isFullDet_top : (⊤ : OpenSubgroup (GL ι (Additive zHat.{u}))).IsFullDet := by
  rw [isFullDet_iff, OpenSubgroup.toSubgroup_top]
  exact Subgroup.map_top_of_surjective _ GeneralLinearGroup.det_surjective

/-- **Full determinant as `H ⊔ SL(ι, ℤ̂) = GL ι ℤ̂`:** `H` has full determinant exactly when `H`
and the kernel of the determinant generate `GL ι ℤ̂`. -/
theorem isFullDet_iff_sup_ker_det_eq_top {H : OpenSubgroup (GL ι (Additive zHat.{u}))} :
    H.IsFullDet ↔
      H.toSubgroup ⊔ (GeneralLinearGroup.det : GL ι (Additive zHat.{u}) →* _).ker = ⊤ := by
  rw [isFullDet_iff, ← Subgroup.comap_map_eq, ← Subgroup.comap_top GeneralLinearGroup.det]
  exact (Subgroup.comap_injective GeneralLinearGroup.det_surjective).eq_iff.symm

/-- **Full determinant at a finite level.** If `Γ(N) ≤ H`, then `H` has full determinant exactly
when the reduction of `H` modulo `N` has determinant image all of `(ZMod N)ˣ`. -/
theorem isFullDet_iff_map_det_map_generalLinearGroupMap_toZMod_eq_top
    {H : OpenSubgroup (GL ι (Additive zHat.{u}))} {N : ℕ+}
    (h : (congruenceSubgroup.{u} ι N).toSubgroup ≤ H.toSubgroup) :
    H.IsFullDet ↔
      (H.toSubgroup.map (GeneralLinearGroup.map (toZMod N))).map GeneralLinearGroup.det = ⊤ := by
  rw [isFullDet_iff, ← Subgroup.index_eq_one, ← index_map_det_map_generalLinearGroupMap_toZMod h,
    Subgroup.index_eq_one]

/-! ### The determinant level -/

/-- **The determinant image of an open subgroup is open**: it contains the open subgroup of the
units congruent to `1` modulo the level. -/
theorem isOpen_map_det (H : OpenSubgroup (GL ι (Additive zHat.{u}))) :
    IsOpen (H.toSubgroup.map GeneralLinearGroup.det : Set (Additive zHat.{u})ˣ) :=
  Subgroup.isOpen_mono (ker_unitsMap_toZMod_le_map_det (congruenceSubgroup_level_le H))
    (isOpen_ker_unitsMap_toZMod _)

/-- The **determinant level** of an open subgroup `H` of `GL ι ℤ̂`: the least positive integer `M`
such that every unit of `ℤ̂` congruent to `1` modulo `M` is the determinant of an element of `H`.
Since `det Γ(M)` is the group of these units, it is the level of the open subgroup
`det⁻¹ (det H) = H ⊔ SL(ι, ℤ̂)`. So it plays for the open subgroup `det H` of `ℤ̂ˣ` the role the
level plays for `H`: the `M` with this property are exactly its multiples
(`OpenSubgroup.ker_unitsMap_toZMod_le_map_det_iff_detLevel_dvd`). -/
noncomputable def detLevel (H : OpenSubgroup (GL ι (Additive zHat.{u}))) : ℕ+ :=
  level (OpenSubgroup.comap (GeneralLinearGroup.det : GL ι (Additive zHat.{u}) →* _)
    GeneralLinearGroup.continuous_det ⟨H.toSubgroup.map GeneralLinearGroup.det, isOpen_map_det H⟩)

variable {H K : OpenSubgroup (GL ι (Additive zHat.{u}))}

variable (H) in
/-- **The divisibility criterion for the determinant level.** The determinant image of `H`
contains the units congruent to `1` modulo `M` exactly when the determinant level of `H`
divides `M`. -/
theorem ker_unitsMap_toZMod_le_map_det_iff_detLevel_dvd (M : ℕ+) :
    (Units.map (toZMod.{u} M : Additive zHat.{u} →* ZMod M)).ker ≤
        H.toSubgroup.map GeneralLinearGroup.det ↔
      H.detLevel ∣ M := by
  -- `Γ(M) ≤ det⁻¹ (det H)` exactly when `U(M) = det Γ(M) ≤ det H`.
  rw [detLevel, ← congruenceSubgroup_le_iff_level_dvd, toSubgroup_comap,
    ← Subgroup.map_le_iff_le_comap, map_det_congruenceSubgroup]

variable (H) in
/-- The determinant image of `H` contains the units congruent to `1` modulo the determinant
level. -/
theorem ker_unitsMap_toZMod_detLevel_le :
    (Units.map (toZMod.{u} H.detLevel : Additive zHat.{u} →* ZMod H.detLevel)).ker ≤
      H.toSubgroup.map GeneralLinearGroup.det :=
  (ker_unitsMap_toZMod_le_map_det_iff_detLevel_dvd H _).mpr dvd_rfl

/-- The determinant level is at most any `M` for which `det H` contains the units congruent to
`1` modulo `M`. -/
theorem detLevel_le_of_ker_unitsMap_toZMod_le {M : ℕ+}
    (h : (Units.map (toZMod.{u} M : Additive zHat.{u} →* ZMod M)).ker ≤
      H.toSubgroup.map GeneralLinearGroup.det) :
    H.detLevel ≤ M :=
  PNat.le_of_dvd ((ker_unitsMap_toZMod_le_map_det_iff_detLevel_dvd H M).mp h)

/-- If `Γ(N) ≤ H`, the determinant level of `H` divides `N`. -/
theorem detLevel_dvd_of_congruenceSubgroup_le {N : ℕ+}
    (h : (congruenceSubgroup.{u} ι N).toSubgroup ≤ H.toSubgroup) : H.detLevel ∣ N :=
  (ker_unitsMap_toZMod_le_map_det_iff_detLevel_dvd H N).mp (ker_unitsMap_toZMod_le_map_det h)

variable (H) in
/-- **The determinant level divides the level.** -/
theorem detLevel_dvd_level : H.detLevel ∣ level H :=
  detLevel_dvd_of_congruenceSubgroup_le (congruenceSubgroup_level_le H)

/-- A larger open subgroup has a determinant level dividing that of a smaller one. -/
theorem detLevel_dvd_detLevel_of_le (h : H ≤ K) : K.detLevel ∣ H.detLevel :=
  (ker_unitsMap_toZMod_le_map_det_iff_detLevel_dvd K _).mp
    ((ker_unitsMap_toZMod_detLevel_le H).trans
      (Subgroup.map_mono (OpenSubgroup.toSubgroup_le.mpr h)))

/-- **Determinant level one** is full determinant. -/
@[simp]
theorem detLevel_eq_one_iff : H.detLevel = 1 ↔ H.IsFullDet := by
  rw [← PNat.dvd_one_iff, ← ker_unitsMap_toZMod_le_map_det_iff_detLevel_dvd,
    ker_unitsMap_toZMod_one, top_le_iff, isFullDet_iff]

/-- The whole group has determinant level `1`. -/
@[simp]
theorem detLevel_top : (⊤ : OpenSubgroup (GL ι (Additive zHat.{u}))).detLevel = 1 :=
  detLevel_eq_one_iff.mpr isFullDet_top

/-- **The determinant level is invariant under conjugation.** -/
@[simp]
theorem detLevel_comap_conj (H : OpenSubgroup (GL ι (Additive zHat.{u})))
    (g : GL ι (Additive zHat.{u})) :
    (H.comap (MulAut.conj g : GL ι (Additive zHat.{u}) →* GL ι (Additive zHat.{u}))
      (IsTopologicalGroup.continuous_conj g)).detLevel = H.detLevel := by
  -- `g⁻¹ H g` and `H` have the same determinant image.
  have h : (H.comap (MulAut.conj g : GL ι (Additive zHat.{u}) →* GL ι (Additive zHat.{u}))
      (IsTopologicalGroup.continuous_conj g)).toSubgroup.map GeneralLinearGroup.det =
        H.toSubgroup.map GeneralLinearGroup.det := by
    rw [toSubgroup_comap H _ (IsTopologicalGroup.continuous_conj g), Subgroup.map_det_comap_conj]
  refine PNat.eq <| Nat.dvd_antisymm ?_ ?_ <;>
    rw [← PNat.dvd_iff, ← ker_unitsMap_toZMod_le_map_det_iff_detLevel_dvd]
  · exact h ▸ ker_unitsMap_toZMod_detLevel_le H
  · exact h.symm ▸ ker_unitsMap_toZMod_detLevel_le _

end OpenSubgroup

namespace TauCeti.zHat

variable [Nonempty ι]

/-! ### Open subgroups from finite level -/

/-- The preimage of a subgroup `K` of `GL ι (ZMod N)` has full determinant exactly when the
determinant is surjective on `K`. -/
@[simp]
theorem isFullDet_openSubgroupOfZMod_iff {N : ℕ+} {K : Subgroup (GL ι (ZMod N))} :
    (openSubgroupOfZMod.{u} N K).IsFullDet ↔ K.map GeneralLinearGroup.det = ⊤ := by
  rw [OpenSubgroup.isFullDet_iff_map_det_map_generalLinearGroupMap_toZMod_eq_top
    (congruenceSubgroup_le_openSubgroupOfZMod N K), map_openSubgroupOfZMod]

/-- The preimage of a subgroup at level `N` has determinant level dividing `N`. -/
theorem detLevel_openSubgroupOfZMod_dvd (N : ℕ+) (K : Subgroup (GL ι (ZMod N))) :
    (openSubgroupOfZMod.{u} N K).detLevel ∣ N :=
  OpenSubgroup.detLevel_dvd_of_congruenceSubgroup_le
    (congruenceSubgroup_le_openSubgroupOfZMod N K)

/-! ### The principal congruence subgroups -/

variable (ι) in
/-- **`Γ(n)` has full determinant exactly when `n ≤ 2`**, that is, when `(ZMod n)ˣ` is
trivial. -/
@[simp]
theorem isFullDet_congruenceSubgroup_iff (n : ℕ+) :
    (congruenceSubgroup.{u} ι n).toOpenSubgroup.IsFullDet ↔ (n : ℕ) ≤ 2 := by
  rw [OpenSubgroup.isFullDet_iff, ← Subgroup.index_eq_one, map_det_congruenceSubgroup,
    index_ker_unitsMap_toZMod, Nat.totient_eq_one_iff]
  have := n.pos
  omega

variable (ι) in
/-- The determinant level `d` of `Γ(n)` divides `n` and has `φ(d) = φ(n)`. -/
private theorem detLevel_congruenceSubgroup_dvd_and_totient_eq (n : ℕ+) :
    ((congruenceSubgroup.{u} ι n).toOpenSubgroup.detLevel : ℕ) ∣ n ∧
      ((congruenceSubgroup.{u} ι n).toOpenSubgroup.detLevel : ℕ).totient = (n : ℕ).totient := by
  have hdn := PNat.dvd_iff.mp (OpenSubgroup.detLevel_dvd_of_congruenceSubgroup_le
    (H := (congruenceSubgroup.{u} ι n).toOpenSubgroup) le_rfl)
  refine ⟨hdn, (ker_unitsMap_toZMod_le_ker_unitsMap_toZMod_iff_totient_eq hdn).mp ?_⟩
  rw [← map_det_congruenceSubgroup ι n]
  exact OpenSubgroup.ker_unitsMap_toZMod_detLevel_le (congruenceSubgroup.{u} ι n).toOpenSubgroup

variable (ι) in
/-- **The determinant level of `Γ(n)` is `n` unless `n ≡ 2 mod 4`.** -/
theorem detLevel_congruenceSubgroup_of_mod_four_ne_two {n : ℕ+} (hn : (n : ℕ) % 4 ≠ 2) :
    (congruenceSubgroup.{u} ι n).toOpenSubgroup.detLevel = n := by
  obtain ⟨hdn, hφ⟩ := detLevel_congruenceSubgroup_dvd_and_totient_eq.{u} ι n
  -- `φ(d) = φ(n)` with `d ∣ n` leaves `n = d` or `n = 2d`, and `n = 2d` forces `n ≡ 2 mod 4`.
  refine PNat.eq ((Nat.eq_or_eq_of_totient_eq_totient hdn hφ).resolve_right fun h ↦ hn ?_)
  have hd := (congruenceSubgroup.{u} ι n).toOpenSubgroup.detLevel.pos
  rcases Nat.even_or_odd ((congruenceSubgroup.{u} ι n).toOpenSubgroup.detLevel : ℕ) with he | ho
  · have := Even.eq_of_totient_eq_totient hdn he hφ
    omega
  · obtain ⟨k, hk⟩ := ho
    omega

variable (ι) in
/-- **The determinant level of `Γ(2m)` is `m` for odd `m`.** Reduction `(ZMod 2m)ˣ → (ZMod m)ˣ`
is then an isomorphism, so every unit congruent to `1` modulo `m` is congruent to `1`
modulo `2m`. For `ι` with two indices `Γ(2m)` has level `2m`
(`TauCeti.zHat.level_congruenceSubgroup`), so the determinant level can be strictly smaller than
the level. -/
theorem detLevel_congruenceSubgroup_two_mul_of_odd {m : ℕ+} (hm : Odd (m : ℕ)) :
    (congruenceSubgroup.{u} ι (2 * m)).toOpenSubgroup.detLevel = m := by
  obtain ⟨-, hφ⟩ := detLevel_congruenceSubgroup_dvd_and_totient_eq.{u} ι (2 * m)
  rw [PNat.mul_coe, PNat.val_ofNat, Nat.totient_two_mul_of_odd hm] at hφ
  -- `U(m) ≤ U(2m)`, so the determinant level `d` divides `m`; as `φ(d) = φ(m)` and `m` is odd, it
  -- is `m`.
  have hdm : (congruenceSubgroup.{u} ι (2 * m)).toOpenSubgroup.detLevel ∣ m := by
    rw [← OpenSubgroup.ker_unitsMap_toZMod_le_map_det_iff_detLevel_dvd, map_det_congruenceSubgroup,
      ker_unitsMap_toZMod_le_ker_unitsMap_toZMod_iff_totient_eq
        (by rw [PNat.mul_coe, PNat.val_ofNat]; exact dvd_mul_left _ _),
      PNat.mul_coe, PNat.val_ofNat, Nat.totient_two_mul_of_odd hm]
  refine PNat.eq ((Nat.eq_or_eq_of_totient_eq_totient (PNat.dvd_iff.mp hdm) hφ).resolve_right
    fun h ↦ ?_)
  obtain ⟨k, hk⟩ := hm
  omega

end TauCeti.zHat
