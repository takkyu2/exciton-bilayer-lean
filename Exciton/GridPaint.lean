module

public import Exciton.GridMap

/-! Recognition of the tree by coordinates, including the mirror plane. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

variable {U w : ℝ} {e f : Twig d s r}

def signAt (t : ℤ) := decide (0 ≤ t)

theorem sign_radius (t : ℤ) : place (signAt t) |t| = t := by
  simp only [place,signAt,decide_eq_true_eq,abs_eq_max_neg]
  split <;> omega

omit [NeZero s] [NeZero r] in
theorem free_axis (hp : Fits d s r p) (hz : p.z ≠ 0) : Allowed d .z := by
  exact .inr (by by_contra! he; exact hz (hp.2.2.2.2 (by simpa using he)))

omit [NeZero s] [NeZero r] in
theorem plane_map (hp : Fits d s r p) (hy : p.y = 0) (hc : cross p) :
    MapOf d s r p := by
  by_cases hz : p.z = 0
  · by_cases hx : p.x = 0
    · exact .inl (Spot.ext hx hy hz)
    refine .inr (.inl ⟨(xDir d,signAt p.x),|p.x|,abs_pos.mpr hx,hp.1,?_⟩)
    exact Spot.ext (sign_radius p.x).symm hy hz
  have hx := hc.resolve_right hz
  refine .inr (.inl ⟨(⟨.z,free_axis hp hz⟩,signAt p.z),|p.z|,abs_pos.mpr hz,hp.2.2.2.1,?_⟩)
  exact Spot.ext hx hy (sign_radius p.z).symm

omit [NeZero s] [NeZero r] in
theorem leaf_map (hp : Fits d s r p) (hy : p.y = 1) (hc : regular s r p) :
    MapOf d s r p := by
  obtain ⟨hc,l,hl⟩ := hc
  by_cases hz : p.z = 0
  · refine .inr (.inr ⟨(xDir d,signAt p.x),l,?_⟩)
    rw [← hl,rad,hz,abs_zero,add_zero]
    exact Spot.ext (sign_radius p.x).symm hy hz
  have hx := hc.resolve_right hz
  refine .inr (.inr ⟨(⟨.z,free_axis hp hz⟩,signAt p.z),l,?_⟩)
  rw [← hl,rad,hx,abs_zero,zero_add]
  exact Spot.ext hx hy (sign_radius p.z).symm

omit [NeZero s] [NeZero r] in
theorem map_shade (hp : Fits d s r p) (he : shade s r p) : MapOf d s r p := by
  rcases he with ⟨hy,hc⟩ | ⟨hz,hx⟩ | ⟨hy,hc⟩ | ⟨hz,hx,l,hl⟩
  · exact plane_map hp hy hc
  · rcases hp.2.1.eq_or_lt with hy|hy
    · exact plane_map hp hy.symm (.inr hz)
    refine .inr (.inl ⟨(yDir d,signAt p.x),p.y,hy,hp.2.2.1,?_⟩)
    have ht := sign_radius p.x
    rw [hx] at ht
    exact Spot.ext ht.symm rfl hz
  · exact leaf_map hp hy hc
  refine .inr (.inr ⟨(yDir d,signAt p.x),l,?_⟩)
  have ht := sign_radius p.x
  rw [hx] at ht
  exact Spot.ext ht.symm hl hz

theorem ink (h : Wide s r) (hp : Fits d s r p) :
    shade s r p ↔ ∃ x : Wood d s r, position x = p :=
  (Iff.intro (map_shade hp) (mapped h)).trans (map_iff h p)

end Atlas

end Exciton
