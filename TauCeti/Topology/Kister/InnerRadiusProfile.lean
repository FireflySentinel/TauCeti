/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain.InnerRadius
public import TauCeti.Analysis.Convex.Sequence.Interpolation
public import TauCeti.Analysis.Normed.Module.Ball.Radial.Rescaling
public import TauCeti.Analysis.SpecialFunctions.Ramp
public import TauCeti.Topology.Kister.Family

/-!
# The radial part of Kister's deformation

For a self-embedding `g` of a finite dimensional real normed space fixing `0`, the inner radii of
`g` on the closed balls of integer radius, interpolated linearly, give a profile
`innerRadiusProfile g`. The radial map with this profile maps the closed ball of radius `m` into the
image of that ball under `g`. The profiles `innerRadiusProfileHomotopy g t` form a homotopy,
continuous in `g` and `t`, from `innerRadiusProfile g` to the identity on the nonnegative reals:
they are the convex combinations of the two.

## Main definitions

* `TauCeti.Kister.innerRadiusProfile`, `TauCeti.Kister.innerRadiusProfileHomotopy`: the profile and
  its homotopy to the identity.
* `TauCeti.Kister.innerRadiusFamily`: the continuous family of radial maps with profile
  `innerRadiusProfile g`.

## References

* J. M. Kister, *Microbundles are fibre bundles*, Ann. of Math. 80 (1964), 190–199, Theorem 1.
* Ported from `Novikov/Microbundle/Kister.lean` of
  <https://github.com/FireflySentinel/novikov-conjecture> at commit `e7d14b0`, by Alex Gu,
  and generalised from `ℝⁿ` with the supremum norm to finite dimensional real normed spaces.
-/

public section

noncomputable section

open Set Topology Filter Metric Function

namespace TauCeti.Kister

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The piecewise linear function sending each `m : ℕ` to the inner radius of `g` on the sphere of
radius `m`, and vanishing on the negative reals. -/
def innerRadiusProfile (g : ZeroFixingInjection E) (s : ℝ) : ℝ :=
  linearInterpolate (fun i : ℕ => innerRadius g.val i) (max s 0)

theorem innerRadiusProfile_def (g : ZeroFixingInjection E) (s : ℝ) :
    innerRadiusProfile g s = linearInterpolate (fun i : ℕ => innerRadius g.val i) (max s 0) := (rfl)

@[simp]
theorem innerRadiusProfile_natCast (g : ZeroFixingInjection E) (m : ℕ) :
    innerRadiusProfile g m = innerRadius g.val m := by
  rw [innerRadiusProfile_def, max_eq_left (Nat.cast_nonneg m), linearInterpolate_natCast]

theorem innerRadiusProfile_zero (g : ZeroFixingInjection E) : innerRadiusProfile g 0 = 0 := by
  simpa [innerRadius_zero g.val_apply_zero] using innerRadiusProfile_natCast g 0

@[simp]
theorem innerRadiusProfile_of_nonpos (g : ZeroFixingInjection E) {s : ℝ} (hs : s ≤ 0) :
    innerRadiusProfile g s = 0 := by
  have h := innerRadiusProfile_zero g
  rw [innerRadiusProfile_def, max_self] at h
  rw [innerRadiusProfile_def, max_eq_right hs, h]

theorem innerRadiusProfile_nonneg (g : ZeroFixingInjection E) (s : ℝ) : 0 ≤ innerRadiusProfile g s
    := by
  have h := linearInterpolate_mono (f := fun n : ℕ => (0 : ℝ) + 0 * n)
    (g := fun i : ℕ => innerRadius g.val i) (fun n => by simpa using innerRadius_nonneg _ _)
    (le_max_right s 0)
  rwa [linearInterpolate_affine, zero_mul, add_zero, ← innerRadiusProfile_def] at h

variable [FiniteDimensional ℝ E]

/-- For `a ≥ 0`, the inner radius at `a` depends continuously on the embedding. -/
theorem continuous_innerRadius_val {a : ℝ} (ha : 0 ≤ a) :
    Continuous fun g : ZeroFixingInjection E => innerRadius g.val a := by
  refine continuous_const.innerRadius (fun _ => ha) ?_
  simpa only [ZeroFixingInjection.toFamily_apply] using
    (ZeroFixingInjection.toFamily E).continuous_uncurry.continuousOn

/-- The profile `innerRadiusProfile g` is jointly continuous in the embedding `g` and the radius. -/
theorem continuous_innerRadiusProfile :
    Continuous fun w : ZeroFixingInjection E × ℝ => innerRadiusProfile w.1 w.2 := by
  simp only [innerRadiusProfile_def]
  refine (continuous_snd.max continuous_const).linearInterpolate
    (f := fun (w : ZeroFixingInjection E × ℝ) (i : ℕ) => innerRadius w.1.val i) fun n => ?_
  exact (continuous_innerRadius_val (Nat.cast_nonneg n)).comp continuous_fst

private theorem innerRadius_lt_innerRadius_succ [Nontrivial E] (g : ZeroFixingInjection E)
    (i : ℕ) : innerRadius g.val i < innerRadius g.val (i + 1 : ℕ) :=
  innerRadius_lt_of_lt rfl (by exact_mod_cast i.lt_succ_self) g.val.continuous.continuousOn
    g.property.1.injOn ⟨0, mem_closedBall_self (Nat.cast_nonneg i), g.val_apply_zero⟩

private theorem monotone_innerRadius_natCast (g : ZeroFixingInjection E) :
    Monotone fun i : ℕ => innerRadius g.val i := by
  cases subsingleton_or_nontrivial E
  · intro i j _
    simp
  exact monotone_nat_of_le_succ fun i => (innerRadius_lt_innerRadius_succ g i).le

/-- On a nontrivial space the profile `innerRadiusProfile g` increases strictly on the nonnegative
reals. -/
theorem innerRadiusProfile_lt_of_lt [Nontrivial E] (g : ZeroFixingInjection E) {s s' : ℝ} (hs : 0
    ≤ s)
    (h : s < s') : innerRadiusProfile g s < innerRadiusProfile g s' := by
  rw [innerRadiusProfile_def, innerRadiusProfile_def, max_eq_left hs, max_eq_left (hs.trans h.le)]
  exact (strictMono_nat_of_lt_succ (innerRadius_lt_innerRadius_succ g)).linearInterpolate h

theorem monotone_innerRadiusProfile (g : ZeroFixingInjection E) : Monotone (innerRadiusProfile g)
    := fun s s' h => by
  rw [innerRadiusProfile_def, innerRadiusProfile_def]
  exact (monotone_innerRadius_natCast g).linearInterpolate (max_le_max h le_rfl)

/-- The homotopy of profiles from `innerRadiusProfile g` at time `0` to, on the nonnegative reals,
the identity at time `1`: their convex combination. -/
def innerRadiusProfileHomotopy (g : ZeroFixingInjection E) (t s : ℝ) : ℝ :=
  (1 - ramp 0 1 t) * innerRadiusProfile g s + ramp 0 1 t * max s 0

omit [FiniteDimensional ℝ E] in
theorem innerRadiusProfileHomotopy_def (g : ZeroFixingInjection E) (t s : ℝ) :
    innerRadiusProfileHomotopy g t s = (1 - ramp 0 1 t) * innerRadiusProfile g s + ramp 0 1 t *
      max s 0 := (rfl)

/-- The profiles `innerRadiusProfileHomotopy g t` are jointly continuous in the embedding, the time
and the radius. -/
theorem continuous_innerRadiusProfileHomotopy :
    Continuous fun w : ZeroFixingInjection E × ℝ × ℝ => innerRadiusProfileHomotopy w.1 w.2.1 w.2.2
      := by
  simp only [innerRadiusProfileHomotopy_def]
  have hu : Continuous fun w : ZeroFixingInjection E × ℝ × ℝ => ramp 0 1 w.2.1 :=
    (continuous_ramp 0 1).comp (continuous_fst.comp continuous_snd)
  exact ((continuous_const.sub hu).mul (continuous_innerRadiusProfile.comp
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).add
    (hu.mul ((continuous_snd.comp continuous_snd).max continuous_const))

omit [FiniteDimensional ℝ E] in
@[simp]
theorem innerRadiusProfileHomotopy_of_nonpos (g : ZeroFixingInjection E) (t : ℝ) {s : ℝ} (hs : s ≤
    0) :
    innerRadiusProfileHomotopy g t s = 0 := by
  simp [innerRadiusProfileHomotopy_def, innerRadiusProfile_of_nonpos g hs, max_eq_right hs]

omit [FiniteDimensional ℝ E] in
theorem innerRadiusProfileHomotopy_zero_right (g : ZeroFixingInjection E) (t : ℝ) :
    innerRadiusProfileHomotopy g t 0 = 0 :=
  innerRadiusProfileHomotopy_of_nonpos g t le_rfl

omit [FiniteDimensional ℝ E] in
/-- At time `0` the homotopy of profiles is `innerRadiusProfile g`. -/
@[simp]
theorem innerRadiusProfileHomotopy_zero_left (g : ZeroFixingInjection E) :
    innerRadiusProfileHomotopy g 0 = innerRadiusProfile g := by
  funext s
  simp [innerRadiusProfileHomotopy_def, ramp_self]

omit [FiniteDimensional ℝ E] in
/-- From time `1` on the homotopy of profiles is the identity on the nonnegative reals. -/
@[simp]
theorem innerRadiusProfileHomotopy_of_one_le (g : ZeroFixingInjection E) {t s : ℝ} (ht : 1 ≤ t)
    (hs : 0 ≤ s) :
    innerRadiusProfileHomotopy g t s = s := by
  have h : ramp 0 1 t = 1 := ramp_eq_one one_pos (by rwa [zero_add])
  simp [innerRadiusProfileHomotopy_def, h, max_eq_left hs]

/-- On a nontrivial space the profiles `innerRadiusProfileHomotopy g t` increase strictly on the
nonnegative reals. -/
theorem innerRadiusProfileHomotopy_lt_of_lt [Nontrivial E] (g : ZeroFixingInjection E) (t : ℝ) {s
    s' : ℝ}
    (hs : 0 ≤ s) (h : s < s') : innerRadiusProfileHomotopy g t s < innerRadiusProfileHomotopy g t
        s' := by
  have h₁ := innerRadiusProfile_lt_of_lt g hs h
  rw [innerRadiusProfileHomotopy_def, innerRadiusProfileHomotopy_def, max_eq_left hs, max_eq_left
      (hs.trans h.le)]
  rcases (ramp_le_one 0 1 t).lt_or_eq with hu | hu
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ (sub_pos.mpr hu))
      (mul_le_mul_of_nonneg_left h.le (ramp_nonneg _ _ _))
  · simpa [hu] using h

/-- On a nontrivial space the profile of a surjective embedding is unbounded. -/
theorem exists_le_innerRadiusProfile [Nontrivial E] (g : ZeroFixingInjection E) (hg : Surjective
    g.val)
    (R : ℝ) : ∃ s, 0 ≤ s ∧ R ≤ innerRadiusProfile g s := by
  have hcover : closedBall (0 : E) (max R 0) ⊆ ⋃ m : ℕ, g.val '' ball 0 m := by
    rw [← image_iUnion, iUnion_ball_nat, image_univ, hg.range_eq]
    exact subset_univ _
  obtain ⟨m, hm⟩ := (isCompact_closedBall (0 : E) (max R 0)).elim_directed_cover _
    (fun m => g.isOpenEmbedding.isOpenMap _ isOpen_ball) hcover
    (Monotone.directed_le fun a b hab => image_mono (ball_subset_ball (by exact_mod_cast hab)))
  refine ⟨m, Nat.cast_nonneg m, (le_max_left R 0).trans ?_⟩
  rw [innerRadiusProfile_natCast]
  exact (closedBall_subset_image_iff_le_innerRadius rfl g.val.continuous.continuousOn
    g.property.1.injOn ⟨0, mem_closedBall_self (Nat.cast_nonneg m), g.val_apply_zero⟩).mp
    (hm.trans (image_mono ball_subset_closedBall))

/-- The radial map with profile `innerRadiusProfileHomotopy g t` is injective. -/
theorem radialMap_innerRadiusProfileHomotopy_injective (g : ZeroFixingInjection E) (t : ℝ) :
    Injective (radialMap (E := E) (innerRadiusProfileHomotopy g t)) := by
  cases subsingleton_or_nontrivial E
  · exact injective_of_subsingleton _
  exact StrictMonoOn.radialMap_injective (fun s hs _ _ h => innerRadiusProfileHomotopy_lt_of_lt g
      t hs h)
    (innerRadiusProfileHomotopy_zero_right g t).ge

/-- The radial map with profile `innerRadiusProfileHomotopy g t` is surjective if `g` is. -/
theorem radialMap_innerRadiusProfileHomotopy_surjective (g : ZeroFixingInjection E) (hg :
    Surjective g.val) (t : ℝ) :
    Surjective (radialMap (E := E) (innerRadiusProfileHomotopy g t)) := by
  cases subsingleton_or_nontrivial E
  · exact fun y => ⟨y, Subsingleton.elim _ _⟩
  refine ContinuousOn.radialMap_surjective (continuous_innerRadiusProfileHomotopy.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn
    (innerRadiusProfileHomotopy_zero_right g t).le fun R => ?_
  obtain ⟨s, hs, hR⟩ := exists_le_innerRadiusProfile g hg R
  have h₁ : R ≤ innerRadiusProfile g (max s R) := hR.trans (monotone_innerRadiusProfile g
      (le_max_left _ _))
  have h₂ : R ≤ max (max s R) 0 := le_max_of_le_left (le_max_right _ _)
  refine ⟨max s R, le_max_of_le_left hs, ?_⟩
  rw [innerRadiusProfileHomotopy_def]
  nlinarith [mul_nonneg (sub_nonneg.mpr (ramp_le_one 0 1 t)) (sub_nonneg.mpr h₁),
    mul_nonneg (ramp_nonneg 0 1 t) (sub_nonneg.mpr h₂)]

variable (E) in
/-- The radial maps with profile `innerRadiusProfile g`: `x` is sent radially to norm
`innerRadiusProfile g ‖x‖`. -/
def innerRadiusFamily : ZeroFixingInjectionFamily E (ZeroFixingInjection E) where
  toFun g := radialMap (innerRadiusProfile g)
  continuous_uncurry := continuous_snd.radialMap
    (continuous_innerRadiusProfile.comp (continuous_fst.prodMk continuous_snd.norm))
    fun w _ => innerRadiusProfile_zero w.1
  injective g := innerRadiusProfileHomotopy_zero_left g ▸
      radialMap_innerRadiusProfileHomotopy_injective g 0
  map_zero _ := radialMap_zero _

@[simp]
theorem innerRadiusFamily_apply (g : ZeroFixingInjection E) (x : E) :
    innerRadiusFamily E g x = radialMap (innerRadiusProfile g) x :=
  (rfl)

/-- The radial family maps the closed ball of integer radius `k` into the image of that ball under
`g`. -/
theorem image_innerRadiusFamily_closedBall_subset (g : ZeroFixingInjection E) (k : ℕ) :
    innerRadiusFamily E g '' closedBall 0 k ⊆ g.val '' closedBall 0 k := by
  refine Subset.trans ?_ (closedBall_innerRadius_subset rfl g.val.continuous.continuousOn
    g.property.1.injOn ⟨0, mem_closedBall_self (Nat.cast_nonneg k), g.val_apply_zero⟩)
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closedBall_zero_iff] at hx ⊢
  rw [innerRadiusFamily_apply, norm_radialMap (innerRadiusProfile_zero g)
      (innerRadiusProfile_nonneg g _), ← innerRadiusProfile_natCast]
  exact monotone_innerRadiusProfile g hx

/-- The radial family of a surjective embedding is surjective. -/
theorem innerRadiusFamily_surjective (g : ZeroFixingInjection E) (hg : Surjective g.val) :
    Surjective (innerRadiusFamily E g) := by
  rw [funext (innerRadiusFamily_apply g), ← innerRadiusProfileHomotopy_zero_left]
  exact radialMap_innerRadiusProfileHomotopy_surjective g hg 0

omit [FiniteDimensional ℝ E] in
/-- Near the origin the radial map with profile `innerRadiusProfile g` is the dilation by the inner
radius of `g` at radius `1`. -/
theorem radialMap_innerRadiusProfile_eq_smul (g : ZeroFixingInjection E) {x : E} (hx : ‖x‖ ≤ 1) :
    radialMap (innerRadiusProfile g) x = innerRadius g.val 1 • x := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  have h : innerRadiusProfile g ‖x‖ = innerRadius g.val 1 * ‖x‖ := by
    rw [innerRadiusProfile_def, max_eq_left (norm_nonneg x),
      linearInterpolate_of_mem_Icc (n := 0) _ ⟨by simp, by simpa using hx⟩]
    simp [innerRadius_zero g.val_apply_zero, mul_comm]
  rw [radialMap_def, h, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr h0)]

end TauCeti.Kister
