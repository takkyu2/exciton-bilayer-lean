module

public import Exciton.GaleAverage
public import Exciton.FloeDip

/-! The translated insertion is a positive bounded factor with a finite integral on every fiber. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Glaze MeasureTheory Filter Topology Real
variable {A : ι → ℝ} {Λ D R α β γ ε : ℝ} {φ ψ f g : Wind N → ℝ}
    {p w : Wind N} {l₀ : List (Wind N)} {B : ℕ}

variable {I : Type} [Fintype I] {L : List (Packet N)}
    {v : I → Wind N} {b : I → ℝ}

variable [DecidableEq I] {T₀ : Type} [Fintype T₀] [Nonempty T₀] {V : I → T₀ → Wind N} {f₀ : I → T₀ → ℝ}
    {a : ι} {c : I → Point N} {d₀ : I → ℕ}

theorem Dominated.times (hf : Dominated f) (hg : Continuous g) (ht : ∀ p, g p ∈ Set.Icc (0:ℝ) α) :
    Dominated (fun p => g p * f p) := by
  obtain ⟨h,M,hM⟩ := hf
  refine ⟨hg.mul h,α*M,fun p => ?_⟩
  rw [abs_mul,abs_of_nonneg (ht p).1,mul_assoc]
  exact (mul_le_mul_of_nonneg_right (ht p).2 (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (hM _) ((ht p).1.trans (ht p).2))

theorem Dominated.gauge (hf : Dominated f) (A : ι → ℝ) (Λ : ℝ) (y : Point N) :
    Dominated (fun p => gaugeLoss A Λ y p * f p) :=
  hf.times (α:=3) (gauge_cont ..) fun _ =>
    ⟨zero_le_one.trans (gauge_range ..).1,(gauge_range ..).2⟩

theorem Dominated.deficit (hf : Dominated f) (A : ι → ℝ) (Λ : ℝ) (x y : Point N) :
    Dominated (fun p => Vortex.deficit A Λ x y p * f p) :=
  hf.times (deficit_cont ..) (deficit_range A Λ x y)

theorem anchor_gauge (d : GaussianDomain A N Λ) (hf : Dominated f) (y : Point N) (p : Wind N) :
    anchored A Λ (fun q => gaugeLoss A Λ y q * f q) p =
    anchored A Λ f p + (∑ x, anchored A Λ (fun q => deficit A Λ x (x+y) q * f q) p) /
      Fintype.card (Point N) := by
  have hi (x) := d.integrable (hf.deficit A Λ x (x+y)) p
  simp only [anchored,gaugeLoss,add_mul,one_mul,div_mul_eq_mul_div,sum_mul]
  rw [integral_add (d.integrable hf p) ((integrable_finsetSum _ (fun x _ => hi x)).div_const _),
    integral_div,integral_finsetSum _ (fun x _ => hi x)]

omit [DecidableEq I] in
theorem central_gauge (d : GaussianDomain A N Λ) (hf : Dominated f) (y : Point N) :
    central A Λ v b (fun q => gaugeLoss A Λ y q * f q) 0 =
    central A Λ v b f 0 + (∑ x, central A Λ v b (fun q => deficit A Λ x (x+y) q * f q) 0) /
      Fintype.card (Point N) := by
  simp only [central,anchor_gauge d hf,mul_add,← mul_div_assoc,mul_sum,sum_add_distrib,← sum_div]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun (x : Point N) (i : I) =>
    exp (-b i) * anchored A Λ (fun q => deficit A Λ x (x+y) q * f q) (0+v i))]

end Exciton.Boreas.Vortex
