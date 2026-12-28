module

public import Exciton.FlintPair

/-! Secant comparison with a second real observation differentiated in tandem. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {r h : E → ℝ} {b : E → E} {l m : List E}

variable {k : E → ℝ} {b' : E → E}

variable [FiniteDimensional ℝ E]

theorem Mild.corner_chord {P : ℝ → E} {F : ℝ → ℝ} (j : Mild f g H D a) (x y : E)
    (hr : Traced (joined g r y) (coupled H b y)) (hb : Fits W (B+ray a) d)
    (hh : Traced h b') (h₁ : Cornered W (B+ray a) d c H b b' k)
    (hp : ∀ t, HasDerivAt P (coupled H b y (x+t • a)) t)
    (hf : ∀ t, HasDerivAt F (joined b' k y (x+t • a)) t)
    (hst : s < t) :
    let u := (joined g r y (x+t • a)-joined g r y (x+s • a))/(tally g a x t-tally g a x s)
    0 ≤ margin W B d c y ((t-s)⁻¹ • ((P t-u • g (x+t • a))-(P s-u • g (x+s • a)))) +
      (t-s)⁻¹*((F t-u*h (x+t • a))-(F s-u*h (x+s • a))) := by
  intro u
  let Q (k : ℝ) := P k-u • g (x+k • a)
  let q := (t-s)⁻¹ • (Q t - Q s)
  have hv (k) : HasDerivAt Q (augment H b (x+k • a) (y-u • a)) k := by
    have h := (hp k).fun_sub ((j.slope x a k).const_smul u)
    simp only [augment,map_sub,map_smul,Q,coupled] at h ⊢
    convert h using 1
    abel
  let J (t : ℝ) := F t-u*h (x+t • a)
  have hj (t : ℝ) : HasDerivAt J (joined b' k (y-u • a) (x+t • a)) t := by
    have ht := (hf t).fun_sub ((hh.slope x a t).const_mul u)
    simpa only [J,joined,dot_swap (y-u • a),map_sub,map_smul,smul_eq_mul,
      dot_swap _ y,dot_swap _ a,sub_add_eq_add_sub] using ht
  have hm := margin_pair (c:=c) (y:=y-u • a) hb hv hj
    (fun r => h₁ (x+r • a) _) hst
  have he : dot a (P t) - dot a (P s) =
      joined g r y (x+t • a) - joined g r y (x+s • a) := by
    let J (k : ℝ) := dot a (P k) - joined g r y (x+k • a)
    have hd (k : ℝ) : HasDerivAt J 0 k := by
      simpa only [sub_self] using (linear_deriv (hp k) (dot a)).fun_sub (hr.slope x a k)
    have h := is_const_of_deriv_eq_zero (f:=J)
      (fun k => (hd k).differentiableAt) (fun k => (hd k).deriv) t s
    unfold J at h
    linarith only [h]
  have hn := sub_pos.mpr (j.tally_mono x hst)
  have hu : dot a q = u := by
    have ht : u * (tally g a x t-tally g a x s) =
        joined g r y (x+t • a)-joined g r y (x+s • a) := div_mul_cancel₀ _ hn.ne'
    unfold tally at ht
    simp only [q,Q,map_smul,map_sub,smul_eq_mul]
    rw [mul_comm,← div_eq_mul_inv,div_eq_iff (sub_pos.mpr hst).ne']
    linarith only [ht,he]
  have ha : y-u • a+(B+ray a) q = y+B q := by
    rw [LinearMap.add_apply,ray_apply,hu]
    abel
  change 0 ≤ margin W (B+ray a) d c (y-u • a) q + (t-s)⁻¹*(J t-J s) at hm
  unfold margin at hm
  rwa [ha] at hm


end Exciton.Glaze
