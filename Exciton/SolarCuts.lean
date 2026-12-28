module

public import Exciton.SolarMass

/-! Quantile nodes and reflection symmetry on a full period. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Solis
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Topology Real
variable {R L h x y t a b c u v d δ : ℝ} {n m : ℕ}


def quant (R : ℝ) := Function.invFun (mass R)

theorem mass_quant (hR : 0 < R) (hx : 0 ≤ x) (hx' : x ≤ period R) :
    mass R (quant R x) = x := by
  have hs : Set.Icc 0 (period R) ⊆ mass R '' Set.Icc 0 (period R) := by
    have ht := intermediate_value_Icc (period_pos hR).le
      (continuous_iff_continuousAt.mpr fun t => (mass_deriv hR t).continuousAt).continuousOn
    rwa [mass_zero,mass_full hR] at ht
  obtain ⟨t,_,he⟩ := hs ⟨hx,hx'⟩
  exact Function.invFun_eq ⟨t,he⟩

structure Mesh (R h : ℝ) (n : ℕ) : Prop where
  pos : 0 < R
  step : 0 < h
  length : n*h = period R

def cut (R h : ℝ) (i : ℕ) := quant R (i*h)
def node (R h : ℝ) (i : ℕ) := quant R ((i+1/2:ℝ)*h)

theorem Mesh.cut_mass (q : Mesh R h n) (i : ℕ) (hi : i ≤ n) :
    mass R (cut R h i) = i*h := by
  have hh := q.step
  exact mass_quant q.pos (by positivity)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hh.le).trans q.length.le)

theorem Mesh.node_mass (q : Mesh R h n) (i : ℕ) (hi : i < n) :
    mass R (node R h i) = (i+1/2:ℝ)*h := by
  have hh := q.step
  have he : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
  exact mass_quant q.pos (by positivity)
    ((mul_le_mul_of_nonneg_right (by linarith) hh.le).trans q.length.le)

theorem Mesh.start (q : Mesh R h n) : cut R h 0 = 0 := by
  apply (mass_strict q.pos).injective
  rw [q.cut_mass 0 (Nat.zero_le _),mass_zero,Nat.cast_zero,zero_mul]

theorem Mesh.stop (q : Mesh R h n) : cut R h n = period R := by
  apply (mass_strict q.pos).injective
  rw [q.cut_mass n le_rfl,mass_full q.pos,q.length]

theorem Mesh.locates (q : Mesh R h n) (i : ℕ) (hi : i < n) :
    node R h i ∈ Set.Icc (cut R h i) (cut R h (i+1)) := by
  have ht := mass_strict q.pos
  rw [Set.mem_Icc,← ht.le_iff_le,← ht.le_iff_le (a:=node R h i),
    q.cut_mass i hi.le,q.node_mass i hi,q.cut_mass (i+1) hi,Nat.cast_add,Nat.cast_one]
  constructor <;> linarith only [q.step]

theorem Mesh.flip (q : Mesh R h n) (i : Fin n) :
    node R h i.rev.val = period R - node R h i.val := by
  have he : i.rev.val + i.val + 1 = n := by simp [Fin.rev]; omega
  have ht : (i.rev.val:ℝ) + i.val + 1 = n := by exact_mod_cast he
  apply (mass_strict q.pos).injective
  rw [q.node_mass _ i.rev.isLt,mass_flip q.pos,q.node_mass _ i.isLt,← q.length,← ht]
  ring

theorem Mesh.start_far (q : Mesh R h n) (i : ℕ) (hi : i < n) (ht : 0 ≤ t)
    (he : t^2/R ≤ h/2) : t ≤ node R h i := by
  apply (mass_strict q.pos).le_iff_le.mp
  rw [q.node_mass _ hi]
  have hh := q.step
  linarith only [mass_small q.pos ht,he,show 0 ≤ (i:ℝ)*h by positivity]

end Exciton.Solis
