module

public import Exciton.TrayEdges

/-! Exact counts of the sites and upper bounds on the numbers of contact edges per box. -/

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

abbrev Rack (d : Bool) (s r : ℕ) := Set.range (tray (d:=d) (s:=s) (r:=r))

instance rackFinite (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] : Fintype (Rack d s r) := by
  classical
  exact Set.fintypeRange _

def rackOf (l : Lone d s r) : Rack d s r := ⟨tray l,l,rfl⟩
abbrev Bin (i : Rack d s r) := {l : Lone d s r // rackOf l = i}
instance binNonempty (i : Rack d s r) : Nonempty (Bin i) := by
  obtain ⟨l,hl⟩ := i.property
  exact ⟨l,Subtype.ext hl⟩

theorem small_bin (i : Rack d s r) : Fintype.card (Bin i) ≤ (2*s)^3 := by
  have hh : Function.Injective (fun x : Bin i => address x.val) := by
    intro x y he
    exact Subtype.ext (tray_ext (congrArg Subtype.val (x.property.trans y.property.symm)) he)
  have ht := Fintype.card_le_of_injective _ hh
  rw [show Fintype.card (Residues s) = (2*s)^3 by
    simp [Residues,pow_succ,mul_assoc]] at ht
  exact ht

theorem sum_bins (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] :
    ∑ i : Rack d s r, Fintype.card (Bin i) = Fintype.card (Lone d s r) := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv rackOf)

theorem entire_population (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] :
    population (sizes (Bin (d:=d) (s:=s) (r:=r))) = (Fintype.card (Lone d s r):ℝ) := by
  simp only [population,sizes]
  exact_mod_cast sum_bins d s r

def locate {i : Rack d s r} (l : Bin i) : Cell d s r := pack l.val.val

omit [NeZero s] [NeZero r] in
theorem locate_injective (i : Rack d s r) : Function.Injective (locate (i:=i)) :=
  fun _ _ he => Subtype.ext (Subtype.ext (pack_injective he))

abbrev Short (i : Rack d s r) :=
  {e : Bin i × Axis d // ∃ l : Bin i, tip (locate e.1,e.2) = locate l}

instance shortFinite (i : Rack d s r) : Fintype (Short i) := by
  classical exact Subtype.fintype _

theorem small_short (i : Rack d s r) : Fintype.card (Short i) ≤ 3*Fintype.card (Bin i) := by
  have ht := Fintype.card_le_of_injective (fun e : Short i => e.val) Subtype.val_injective
  rw [Fintype.card_prod,mul_comm] at ht
  exact ht.trans (Nat.mul_le_mul_right _ (dim_le d))

def beginAt (i : Rack d s r) (e : Short i) := e.val.1
def endAt (i : Rack d s r) (e : Short i) := e.property.choose

end Atlas

end Exciton
