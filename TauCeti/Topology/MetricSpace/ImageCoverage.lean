/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.Basic

/-!
# Ball coverage by images in metric spaces

A lower distance bound on a compact closed ball forces its open ball's image to contain a
controlled preconnected ball. If a map sends an open ball to an open set and the closed ball to a
closed set, or more generally the closure of the image of the open ball lies in the image of the
closed ball, a preconnected set meeting the image of the open ball and missing the image of the
boundary sphere lies in the image of the open ball (`IsPreconnected.subset_image_ball`). For a
real seminormed target this covers balls (`IsOpen.ball_subset_image_ball`), and gives stability of
the image of a ball under perturbation (`IsOpen.ball_subset_image_of_dist_lt`).

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
* J. M. Kister, *Microbundles are fibre bundles*, Ann. of Math. 80 (1964), 190–199.
* The three results of that form are ported from `Novikov/Microbundle/Germ.lean` of
  <https://github.com/FireflySentinel/novikov-conjecture> at commit `e7d14b0`, by Alex Gu,
  and generalised to a pseudometric source and an arbitrary target.
-/

public section

open Metric Set

/-- Suppose `k` maps the open ball `ball x r` to an open set whose closure lies in the image of the
closed ball. If a preconnected set meets the image of the open ball and misses the image of the
sphere, then it lies in the image of the open ball. -/
theorem IsPreconnected.subset_image_ball {E F : Type*} [PseudoMetricSpace E] [TopologicalSpace F]
    {s : Set F} (hs : IsPreconnected s) {k : E → F} {x : E} {r : ℝ}
    (hopen : IsOpen (k '' ball x r)) (hclosure : closure (k '' ball x r) ⊆ k '' closedBall x r)
    (hmeet : (s ∩ k '' ball x r).Nonempty) (hsphere : ∀ z ∈ sphere x r, k z ∉ s) :
    s ⊆ k '' ball x r := by
  refine hs.subset_of_closure_inter_subset hopen hmeet fun v ⟨hv, hvs⟩ => ?_
  have hv' := hclosure hv
  rw [← ball_union_sphere, image_union] at hv'
  rcases hv' with h | ⟨z, hz, rfl⟩
  · exact h
  · exact absurd hvs (hsphere z hz)

/-- A ball avoiding the image of the sphere and meeting the image of the open ball lies in the
latter, if `k` maps the open ball to an open set and the closed ball to a closed set. -/
theorem IsOpen.ball_subset_image_ball {E F : Type*} [PseudoMetricSpace E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {k : E → F} {x : E} {r δ : ℝ} {y : F}
    (hopen : IsOpen (k '' ball x r))
    (hclosed : IsClosed (k '' closedBall x r)) (hmeet : (ball y δ ∩ k '' ball x r).Nonempty)
    (hsphere : ∀ z ∈ sphere x r, k z ∉ ball y δ) : ball y δ ⊆ k '' ball x r :=
  (convex_ball _ _).isPreconnected.subset_image_ball hopen
    (closure_minimal (image_mono ball_subset_closedBall) hclosed) hmeet hsphere

/-- Let `0 < ε` and suppose that `g` moves every point of the sphere of radius `ε` about `y₀` at
least `δ` away from `g y₀`. Suppose that `k` maps the open ball to an open set and the closed ball
to a closed set, is within `δ / 2` of `g` on the sphere and closer than that to `g y₀` at the
centre. Then `k` covers the open ball of radius `δ / 2` about `g y₀`. -/
theorem IsOpen.ball_subset_image_of_dist_lt {E F : Type*} [PseudoMetricSpace E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {g k : E → F} {y₀ : E} {ε δ : ℝ}
    (hopen : IsOpen (k '' ball y₀ ε)) (hclosed : IsClosed (k '' closedBall y₀ ε)) (hε : 0 < ε)
    (hsep : ∀ y ∈ sphere y₀ ε, δ ≤ dist (g y) (g y₀)) (h₀ : dist (k y₀) (g y₀) < δ / 2)
    (hsphere : ∀ y ∈ sphere y₀ ε, dist (k y) (g y) ≤ δ / 2) :
    ball (g y₀) (δ / 2) ⊆ k '' ball y₀ ε :=
  hopen.ball_subset_image_ball hclosed ⟨k y₀, mem_ball.mpr h₀, y₀, mem_ball_self hε, rfl⟩
    fun y hy hv => by
      have h := dist_triangle_left (g y) (g y₀) (k y)
      linarith [hsep y hy, hsphere y hy, mem_ball.mp hv]

namespace TauCeti

/-- A continuous open map with a lower distance bound covers the corresponding
preconnected ball whenever the closed domain ball is compact. -/
theorem ball_subset_image_of_mul_dist_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [T2Space Y] {f : X → Y} {x : X} {r a : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hK : IsCompact (closedBall x r))
    (hf : ContinuousOn f (closedBall x r)) (hopen : IsOpen (f '' ball x r))
    (hlower : ∀ y ∈ closedBall x r, a * dist y x ≤ dist (f y) (f x))
    (hconn : IsPreconnected (ball (f x) (a * r))) :
    ball (f x) (a * r) ⊆ f '' ball x r := by
  have hclosure : closure (f '' ball x r) ⊆ f '' closedBall x r :=
    closure_minimal (image_mono ball_subset_closedBall) (hK.image_of_continuousOn hf).isClosed
  refine hconn.subset_image_ball hopen hclosure
    ⟨f x, mem_ball_self (mul_pos ha hr), mem_image_of_mem f (mem_ball_self hr)⟩ fun z hz h => ?_
  have := hlower z (sphere_subset_closedBall hz)
  rw [mem_sphere.mp hz] at this
  exact (mem_ball.mp h).not_ge this

end TauCeti
