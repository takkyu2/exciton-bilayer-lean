module

public import Exciton.SolarCoeff

/-! Reversing the chosen subset and taking its complement preserves the Gaussian amplitude. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Solis
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Topology Real
variable {R L h x y t a b c u v d δ : ℝ} {n m : ℕ}


theorem Mesh.total (q : Mesh R h n) :
    ∑ i : Fin n, node R h i.val = (n:ℝ) * period R / 2 := by
  have ht := Equiv.sum_comp (Fin.revPerm (n:=n)) (fun i => node R h i.val)
  change ∑ i : Fin n, node R h i.rev.val = _ at ht
  simp only [q.flip,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  linarith

def reflect (n : ℕ) : Equiv.Perm (Finset (Fin n)) :=
  (Fin.revPerm.finsetCongr).trans (Function.Involutive.toPerm (·ᶜ) compl_compl)

theorem card_reflect (s : Finset (Fin n)) : (reflect n s).card = n-s.card := by
  change (s.map Fin.revPerm.toEmbedding)ᶜ.card = _
  rw [card_compl,Fintype.card_fin,card_map]

theorem Mesh.reflect_sum (q : Mesh R h n) (s : Finset (Fin n)) :
    ∑ i ∈ reflect n s, node R h i.val =
      (n:ℝ)*period R/2 - s.card*period R + ∑ i ∈ s, node R h i.val := by
  have hh := sum_compl_add_sum (s.map Fin.revPerm.toEmbedding) (fun i => node R h i.val)
  rw [q.total,sum_map] at hh
  change (∑ i ∈ reflect n s, node R h i.val) + (∑ i ∈ s, node R h i.rev.val) = _ at hh
  simp only [q.flip,sum_sub_distrib,sum_const,nsmul_eq_mul] at hh
  linarith

theorem Mesh.reflect_factor (q : Mesh R h n) (s : Finset (Fin n)) :
    factor R h (reflect n s) = factor R h s := by
  have ht := card_le_univ s
  rw [Fintype.card_fin] at ht
  rw [factor,factor,q.reflect_sum,card_reflect,Nat.cast_sub ht,← q.length]
  congr 1
  ring

theorem Mesh.coeff_flip (q : Mesh R h n) (hm : m ≤ n) :
    coeff R h n (n-m) = coeff R h n m := by
  rw [coeff,coeff,sum_filter,sum_filter,← Equiv.sum_comp (reflect n)]
  refine sum_congr rfl fun s _ => ?_
  rw [q.reflect_factor,card_reflect]
  have ht := card_le_univ s
  rw [Fintype.card_fin] at ht
  simp only [show n-s.card = n-m ↔ s.card=m by omega]

theorem Mesh.coeff_top (q : Mesh R h n) : coeff R h n n = 1 := by
  simpa only [Nat.sub_zero,coeff_zero] using q.coeff_flip (Nat.zero_le _)

end Exciton.Solis
