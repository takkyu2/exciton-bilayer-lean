module

public import Exciton.GridTiled

/-! Partition all singletons into bounded boxes using the integer quotient of each coordinate. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 512

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

open Torus
variable {i₀ i₁ : Axis d}

variable {c c' : Full d s r} {a₀ a₁ : Cell d s r}

open Magnet Cold Embed Spread
variable {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
  {e f : Duo d s r} {l : Lone d s r}

variable {m n : Twig d s r} {j₁' : Plot d s r}

open Reservoir
variable {l' : Lone d s r} {ω : ℝ}

def bay (s : ℕ) (v : ℤ) : ℤ := v/(2*(s:ℤ))
def rem (s : ℕ) [NeZero s] (v : ℤ) : Fin (2*s) :=
  ⟨(v%(2*(s:ℤ))).toNat,by
    have hs : 0 < 2*(s:ℤ) := by have := NeZero.pos s; positivity
    have := Int.emod_lt_of_pos v hs
    have hh := Int.emod_nonneg v hs.ne'
    omega⟩

theorem rejoin (s : ℕ) [NeZero s] (v : ℤ) :
    stride s (bay s v) + ((rem s v).val:ℤ) = v := by
  have hs : 0 < 2*(s:ℤ) := by have := NeZero.pos s; positivity
  have hh := Int.emod_nonneg v hs.ne'
  unfold rem bay stride
  dsimp only
  rw [Int.toNat_of_nonneg hh,Int.mul_ediv_add_emod]

theorem code_unique (he : bay s t = bay s v) (hh : rem s t = rem s v) : t=v := by
  have ht := rejoin s t
  rw [he,hh,rejoin] at ht
  exact ht.symm

theorem bay_value {i' : ℤ} (ht : window s i' t) : bay s t = i' := by
  have hs : 0 < 2*(s:ℤ) := by have := NeZero.pos s; positivity
  unfold bay
  apply le_antisymm
  · have he : t / (2*(s:ℤ)) < i'+1 := (Int.ediv_lt_iff_lt_mul hs).mpr (by
      have hh := ht.2
      unfold stride at hh
      rw [mul_comm]
      omega)
    omega
  rw [Int.le_ediv_iff_mul_le hs,mul_comm]
  exact le_trans (le_add_of_nonneg_right (by norm_num)) ht.1

theorem bay_contact (ht : inner s t) (hv : inner s v) (he : |t-v| ≤ 1) :
    bay s t = bay s v := by
  obtain ⟨i,hi⟩ := ht
  obtain ⟨j,hj⟩ := hv
  rw [bay_value hi,bay_value hj]
  exact one_box hi hj he

def tray (l : Lone d s r) : Bool × Spot :=
  let p := l.val.2.val
  (l.val.1,⟨bay s p.x,bay s p.y,bay s p.z⟩)

abbrev Residues (s : ℕ) := Fin (2*s) × Fin (2*s) × Fin (2*s)
def address (l : Lone d s r) : Residues s :=
  let p := l.val.2.val
  (rem s p.x,rem s p.y,rem s p.z)

omit [NeZero r] in
theorem tray_ext (ht : tray l = tray l') (hr : address l = address l') : l=l' := by
  simp only [tray,address,Prod.mk.injEq,Spot.mk.injEq] at ht hr
  exact Subtype.ext (Prod.ext ht.1 (Subtype.ext (Spot.ext (code_unique ht.2.1 hr.1)
    (code_unique ht.2.2.1 hr.2.1) (code_unique ht.2.2.2 hr.2.2))))

end Atlas

end Exciton
