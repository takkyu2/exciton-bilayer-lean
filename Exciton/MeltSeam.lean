module

public import Exciton.MeltControl
public import Exciton.PortPressure
public import Exciton.Slabs

/-! Undo the volume rescaling of a physical seam and retain the inverse temperature factor. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]


open Weak
variable {S : ι → ℕ} [∀ i, NeZero (S i)] {m n : ℕ} {β U b C ξ : ℝ} {w : Edge S → ℝ}
    {ρ : ι → ℝ} {K : ι → ℝ}

def responseAt (S : ι → ℕ) [∀ i, NeZero (S i)] (ρ : ι → ℝ) :=
  seam S (scaled S ρ)

theorem seam_scale (S : ι → ℕ) [∀ i, NeZero (S i)] (ρ : ι → ℝ) (ξ : ℝ) :
    seam S (angle S (ξ • ρ)) = (ξ*Fintype.card (Point S)) • responseAt S ρ := by
  rw [responseAt,← seam_smul]
  have hp : 0 < (Fintype.card (Point S):ℝ) := by positivity
  congr 1
  funext i
  rw [Pi.smul_apply,smul_eq_mul,scaled,angle,angle,Pi.smul_apply,smul_eq_mul]
  field_simp

theorem seam_Z (S : ι → ℕ) [∀ i, NeZero (S i)] (w : Edge S → ℝ) (m : ℕ)
    (U β : ℝ) (ρ : ι → ℝ) (ξ : ℝ) :
    Tile.seamZ S w m U β (ξ • ρ) =
      Z (grid w) m U β ((ξ*Fintype.card (Point S)) • responseAt S ρ)
        ((ξ*Fintype.card (Point S)) • (-responseAt S ρ)) := by
  rw [Tile.seamZ,seam_scale,smul_neg]

theorem seam_Z_zero (S : ι → ℕ) [∀ i, NeZero (S i)] (w : Edge S → ℝ) (m : ℕ)
    (U β : ℝ) : Tile.seamZ S w m U β 0 = Z (grid w) m U β 0 0 := by
  simpa only [zero_smul,zero_mul] using seam_Z S w m U β 0 0

theorem seam_control (hg : ∀ i, 3 ≤ S i) (hm : m ≤ Fintype.card (Point S)) (U : ℝ)
    (hβ : 0 < β) (hb : 0 ≤ b) (hc : ∀ e, |w e| ≤ b) (ha : ∀ i, |ρ i| ≤ 1)
    (he : extensive (grid w) β b ≤ C) (ht : 0 < ξ)
    (hr : ξ*Fintype.card (Point S) < 1/C)
    (hs : 12*C^3*(ξ*Fintype.card (Point S)) ≤ 1/(4000*(Fintype.card (Point S):ℝ)^2))
    (h : Tile.seamZ S w m U β (ξ • ρ)+Tile.seamZ S w m U β (-(ξ • ρ)) ≤
       (2-ξ^2/1000)*Tile.seamZ S w m U β 0) :
    1/(4000*β*Fintype.card (Point S)) ≤ stiffness w m U β ρ (-ρ) := by
  let V : ℝ := Fintype.card (Point S)
  have hp : 0 < V := by unfold V; positivity
  have h₁ : ∀ e, |responseAt S ρ e| ≤ 1 := Cold.seam_bound S (scaled_le ha)
  have h₂ : ∀ e, |(-responseAt S ρ) e| ≤ 1 := by simpa using h₁
  rw [← neg_smul,seam_Z,seam_Z,seam_Z_zero,neg_mul] at h
  have hd := drop_curvature (proper hg w) hm U hβ hb hc h₁ h₂ he
    (by positivity : 0 < 1/(4000*V^2)) (mul_pos ht hp) hr hs
    (by rw [show 4*(1/(4000*V^2))*(ξ*V)^2 = ξ^2/1000 by field_simp; norm_num]; exact h)
  have hs' : scaled S (-ρ) = -scaled S ρ := by ext; simp [scaled,angle,neg_div]
  rw [stiffness_scaled w hm,hs',seam_neg]
  exact le_trans (le_of_eq (by
    change 1/(4000*β*V) = V*(1/(4000*V^2)/β)
    field_simp)) (mul_le_mul_of_nonneg_left hd hp.le)

end Torus


end Exciton
