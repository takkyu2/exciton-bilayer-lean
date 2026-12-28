module

public import Exciton.Fugacity
public import Exciton.Through

/-! Finite-volume zero temperature. Spectral decomposition includes every ground eigenvector with its multiplicity. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Filter Topology
variable {J : Type} [Fintype J] [DecidableEq J] {A : Mat J}

def bottom (h : A.IsHermitian) : ℝ := sInf (Set.range h.eigenvalues)

theorem lowest [Nonempty J] (h : A.IsHermitian) :
    (∃ i, h.eigenvalues i = bottom h) ∧ ∀ j, bottom h ≤ h.eigenvalues j := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ h.eigenvalues univ_nonempty
  have he : IsLeast (Set.range h.eigenvalues) (h.eigenvalues i) :=
    ⟨⟨i,rfl⟩,by rintro _ ⟨j,rfl⟩; exact hi j (mem_univ _)⟩
  exact ⟨⟨i,he.csInf_eq.symm⟩,fun j => he.csInf_eq.le.trans (hi j (mem_univ _))⟩

def populations (h : A.IsHermitian) (i : J) : ℝ :=
  if h.eigenvalues i = bottom h then 1 else 0

def multiplicity (h : A.IsHermitian) := ∑ i, populations h i

theorem multiplicity_pos [Nonempty J] (h : A.IsHermitian) : 0 < multiplicity h := by
  obtain ⟨i,hi⟩ := (lowest h).1
  exact sum_pos' (by intros; unfold populations; split <;> norm_num)
    ⟨i,mem_univ _,by simp [populations,hi]⟩

def rotate (h : A.IsHermitian) (B : Mat J) :=
  (h.eigenvectorUnitary.val)ᴴ * B * h.eigenvectorUnitary.val

def groundAverage (h : A.IsHermitian) (B : Mat J) : ℂ :=
  (∑ i, (populations h i:ℂ) * rotate h B i i) / multiplicity h

theorem spectral_sum (h : A.IsHermitian) (B : Mat J) (β : ℝ) :
    (exp ((-β) • A) * B).trace =
      ∑ i, (Real.exp (-β * h.eigenvalues i):ℂ) * rotate h B i i := by
  let W := h.eigenvectorUnitary.val
  let D := diagonal (fun i => (h.eigenvalues i : ℂ))
  have hl : Wᴴ * W = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hr : W * Wᴴ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have he : A = W * D * Wᴴ := h.spectral_theorem
  have ht : Through W A D := by
    rw [Through, he,Matrix.mul_assoc,hl,Matrix.mul_one]
  have hf := ((ht.real (-β)).exp)
  have hg : exp ((-β) • A) = W * exp ((-β) • D) * Wᴴ := by
    rw [← hf,Matrix.mul_assoc,hr,Matrix.mul_one]
  rw [hg,Matrix.mul_assoc _ Wᴴ,trace_mul_cycle,← show rotate h B = Wᴴ * B * W from rfl,
    trace_mul_comm,show D = diagonal (fun i => (h.eigenvalues i:ℂ)) from rfl,
    ← diagonal_smul,exp_entries,Matrix.trace]
  simp [Matrix.diag,diagonal_mul,Complex.real_smul]

theorem cool_entry [Nonempty J] (h : A.IsHermitian) (i : J) :
    Tendsto (fun β : ℝ => Real.exp (β * bottom h) * Real.exp (-β * h.eigenvalues i))
      atTop (𝓝 (populations h i)) := by
  simp_rw [← Real.exp_add,show ∀ β, β * bottom h + -β * h.eigenvalues i =
    -(β * (h.eigenvalues i - bottom h)) from fun β => by ring]
  unfold populations
  split
  · next he => simp [he]
  · next he =>
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_mul_const (sub_pos.mpr (lt_of_le_of_ne ((lowest h).2 i) (Ne.symm he))))

theorem cool_sum [Nonempty J] (h : A.IsHermitian) (B : Mat J) :
    Tendsto (fun β : ℝ => (Real.exp (β * bottom h):ℂ) * (exp ((-β) • A) * B).trace)
      atTop (𝓝 (∑ i, (populations h i:ℂ) * rotate h B i i)) := by
  simp_rw [spectral_sum h B,mul_sum,← mul_assoc,← Complex.ofReal_mul]
  apply tendsto_finsetSum
  intro i _
  exact ((Complex.continuous_ofReal.tendsto _).comp (cool_entry h i)).mul_const _

theorem cool_trace [Nonempty J] (h : A.IsHermitian) :
    Tendsto (fun β : ℝ => Real.exp (β * bottom h) * (exp ((-β) • A)).trace.re)
      atTop (𝓝 (multiplicity h)) := by
  have hl : rotate h 1 = 1 := by
    rw [rotate,Matrix.mul_one]
    exact Unitary.coe_star_mul_self h.eigenvectorUnitary
  simpa [hl,multiplicity,Function.comp_def,-Complex.ofReal_exp] using
    (Complex.continuous_re.tendsto _).comp (cool_sum h 1)

theorem cool_free [Nonempty J] (h : A.IsHermitian) :
    Tendsto (fun β : ℝ => -Real.log (exp ((-β) • A)).trace.re / β) atTop (𝓝 (bottom h)) := by
  have hm := multiplicity_pos h
  have ht := cool_trace h
  have hl := (ht.log hm.ne').div_atTop tendsto_id
  have hr := (tendsto_const_nhds (x := bottom h)).sub hl
  rw [sub_zero] at hr
  apply hr.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (lt_mem_nhds hm)] with β hβ ht'
  have hs := right_ne_zero_of_mul ht'.ne'
  simp only [id_eq,Real.log_mul (Real.exp_pos _).ne' hs,Real.log_exp]
  field_simp
  ring


theorem cool_average [Nonempty J] (h : A.IsHermitian) (B : Mat J) :
    Tendsto (fun β : ℝ => (exp ((-β) • A) * B).trace /
      ((exp ((-β) • A)).trace.re:ℂ)) atTop (𝓝 (groundAverage h B)) := by
  have hr := (Complex.continuous_ofReal.tendsto _).comp (cool_trace h)
  apply ((cool_sum h B).div hr (Complex.ofReal_ne_zero.mpr (multiplicity_pos h).ne')).congr
  intro β
  simp only [Pi.div_apply,Function.comp_apply,Complex.ofReal_mul]
  rw [mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {m : ℕ}

def groundEnergy (g : Net X E) (m : ℕ) (U : ℝ) (A B : E → ℝ) :=
  bottom (H_hermitian g m U A B)

def groundG (g : Net X E) (m : ℕ) (U : ℝ) (x y : X) :=
  groundAverage (H_hermitian g m U 0 0) (block m (exciton x * (exciton y)ᴴ))

def groundCurvature (g : Net X E) (m : ℕ) (U : ℝ) (A B : E → ℝ) :=
  deriv (deriv fun t : ℝ => groundEnergy g m U (t • A) (t • B)) 0

theorem free_limit (g : Net X E) (hm : m ≤ Fintype.card X) (U : ℝ) (A B : E → ℝ) :
    Tendsto (fun β : ℝ => free g m U β A B) atTop (𝓝 (groundEnergy g m U A B)) := by
  let _ := fixed_nonempty hm
  exact cool_free (H_hermitian _ _ _ _ _)

theorem G_limit (g : Net X E) (hm : m ≤ Fintype.card X) (U : ℝ) (x y : X) :
    Tendsto (fun β : ℝ => G g m U β 0 x y) atTop (𝓝 (groundG g m U x y)) := by
  let _ := fixed_nonempty hm
  exact cool_average (H_hermitian _ _ _ _ _) _

end Exciton.Cold
