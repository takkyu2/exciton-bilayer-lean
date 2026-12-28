module

public import Exciton.VortTour

/-! Packing in wrapped coordinate boxes, with a uniform bound independent of the sides. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


variable {L : ℕ} [NeZero L]

omit [NeZero L] in
theorem rad_cast (n : ℕ) : Plane.rad (n : ZMod L) ≤ n := by
  rw [Plane.rad,ZMod.val_natCast]
  exact (min_le_left ..).trans (Nat.mod_le ..)

theorem shifted_val {v : ZMod L} (h : Plane.rad v ≤ s) :
    (v + (s:ZMod L)).val ≤ 2*s := by
  unfold Plane.rad at h
  by_cases hv : v.val ≤ s
  · have hh := ZMod.val_add v (s : ZMod L)
    rw [hh]
    have : (s : ZMod L).val ≤ s := by rw [ZMod.val_natCast]; exact Nat.mod_le ..
    exact (Nat.mod_le ..).trans (by omega)
  have he : ((v.val+s-L : ℕ) : ZMod L) = v + s := by
    rw [Nat.cast_sub (by omega : L ≤ v.val+s),Nat.cast_add,ZMod.natCast_zmod_val,
      ZMod.natCast_self,sub_zero]
  rw [← he,ZMod.val_natCast]
  exact (Nat.mod_le ..).trans (by have := v.val_lt; omega)

theorem quotient_width (hr : 0 < r) (h : m / r = n / r) : m ≤ n + (r-1) := by
  have hm := Nat.mod_add_div m r
  rw [h] at hm
  have := Nat.mod_add_div n r
  have := Nat.mod_lt m hr
  omega

theorem bin_width {a b : ZMod L} (hr : 0 < r) (h : a.val/r = b.val/r) :
    Plane.rad (b-a) ≤ r-1 := by
  rcases le_total a.val b.val with he|he
  · have hd : ((b.val-a.val:ℕ) : ZMod L) = b-a := by
      rw [Nat.cast_sub he,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    rw [← hd]
    exact (rad_cast _).trans (by have := quotient_width hr h.symm; omega)
  let d := a.val-b.val
  have hd : ((L-d:ℕ) : ZMod L) = b-a := by
    rw [Nat.cast_sub (by unfold d; have := a.val_lt; omega : d ≤ L),ZMod.natCast_self,
      show d = a.val-b.val from rfl,Nat.cast_sub he,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    abel
  rw [← hd]
  by_cases hz : d = 0
  · simp [hz,Plane.rad]
  rw [Plane.rad,ZMod.val_natCast_of_lt (by have := a.val_lt; omega : L-d < L)]
  have := quotient_width hr h
  have := a.val_lt
  unfold d at *
  omega

def sparse (Z : Finset (Point N)) (r : ℕ) :=
  ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → 3*(r-1) < distance x y

theorem sparse.box (h : sparse Z r) (hr : 0 < r) (hd : Fintype.card ι ≤ 3)
    (hc : ∀ x ∈ Z, distance o x ≤ 513*r) :
    Z.card ≤ 1027^3 := by
  let a (x : Point N) (i : ι) := (x i-o i)+((513*r:ℕ) : ZMod (N i))
  have ha (x) (hx : x ∈ Z) (i : ι) : (a x i).val / r < 1027 := by
    rw [Nat.div_lt_iff_lt_mul hr]
    have hv := shifted_val (mem_filter.mp (axis_band (hc x hx) i)).2
    unfold a
    omega
  let f : ↥Z → ι → Fin 1027 := fun x i => ⟨_,ha x x.property i⟩
  have hi : Function.Injective f := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ he
    apply Subtype.ext
    change x = y
    by_contra hn
    have hw (i : ι) : Plane.rad (y i - x i) ≤ r-1 := by
      have h₁ : (a x i).val / r = (a y i).val / r := congrArg Fin.val (congrFun he i)
      have h₂ := bin_width hr h₁
      rwa [show a y i - a x i = y i - x i by unfold a; abel] at h₂
    have hb : distance x y ≤ ∑ _i : ι, (r-1) := sum_le_sum fun i _ => hw i
    rw [sum_const,card_univ,smul_eq_mul] at hb
    exact (h x hx y hy hn).not_ge (hb.trans (Nat.mul_le_mul_right _ hd))
  have hh := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] at hh
  exact hh.trans (Nat.pow_le_pow_right (by decide) hd)

end Exciton.Boreas.Vortex
