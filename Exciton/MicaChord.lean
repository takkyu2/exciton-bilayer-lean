module

public import Exciton.MicaFrame

/-! A single extra column carried by the Hessian graph. -/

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

def augment (H : E → E →ₗ[ℝ] E) (b : E → E) (x y : E) := H x y+b x

variable [FiniteDimensional ℝ E]
variable {P : ℝ → E}

theorem margin_chord (hb : Fits W B d) {U V : ℝ → E}
    (hd : ∀ r, HasDerivAt U (V r) r)
    (hm : ∀ r, 0 ≤ margin W B d c y (V r)) (hst : s < t) :
    0 ≤ margin W B d c y ((t-s)⁻¹ • (U t-U s)) := by
  let q := (t-s)⁻¹ • (U t-U s)
  let T := tangent W B d y q
  have hh (r) := linear_deriv (hd r) T
  obtain ⟨r,_,he⟩ := exists_hasDerivAt_eq_slope (fun r => T (U r))
    (fun r => T (V r)) hst (fun z _ => (hh z).continuousAt.continuousWithinAt) (fun z _ => hh z)
  have ht : T (V r) = T q := by rw [he]; simp only [q,map_smul,map_sub,smul_eq_mul,
    div_eq_mul_inv,mul_comm]
  have h := (hm r).trans (hb.support y q (V r))
  change 0 ≤ margin W B d c y q + T (V r-q) at h
  rwa [map_sub,ht,sub_self,add_zero] at h

theorem Mild.aug_chord (j : Mild f g H D a) (x y : E)
    (hr : Traced (joined g r y) (coupled H b y)) (hb : Fits W (B+ray a) d)
    (h₁ : ∀ z, Graph W (B+ray a) (augment H b z) 0 d c)
    (hp : ∀ t, HasDerivAt P (coupled H b y (x+t • a)) t)
    (hst : s < t) :
    let u := (joined g r y (x+t • a)-joined g r y (x+s • a))/(tally g a x t-tally g a x s)
    0 ≤ margin W B d c y ((t-s)⁻¹ • ((P t-u • g (x+t • a))-(P s-u • g (x+s • a)))) := by
  intro u
  let Q (k : ℝ) := P k-u • g (x+k • a)
  let q := (t-s)⁻¹ • (Q t - Q s)
  have hv (k) : HasDerivAt Q (augment H b (x+k • a) (y-u • a)) k := by
    have h := (hp k).fun_sub ((j.slope x a k).const_smul u)
    simp only [augment,map_sub,map_smul,Q,coupled] at h ⊢
    convert h using 1
    abel
  have hh := margin_chord (c:=c) (y:=y-u • a) hb hv
    (fun r => by simpa only [sub_zero] using margin_nonneg.mp (h₁ (x+r • a)) (y-u • a)) hst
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
  change 0 ≤ margin W (B+ray a) d c (y-u • a) q at hh
  unfold margin at hh
  rwa [ha] at hh

end Exciton.Glaze
