module

public import Exciton.GlazeRank

/-! Weighted moments on the real line and two-copy covariance comparison. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

open MeasureTheory

variable {p f g h k : ℝ → ℝ} {b : ℝ}

def Expect (p f : ℝ → ℝ) := ∫ x, p x * f x

def FiniteMean (p f : ℝ → ℝ) := Integrable (fun x => p x * f x)

structure Law (p : ℝ → ℝ) : Prop where
  nn : ∀ x, 0 ≤ p x
  finite : Integrable p
  mass : (∫ x, p x) = 1

structure Joint (p f g : ℝ → ℝ) : Prop where
  first : FiniteMean p f
  second : FiniteMean p g
  prod : FiniteMean p (fun x => f x*g x)

def scatter (p f g : ℝ → ℝ) :=
  Expect p (fun x => f x*g x) - Expect p f * Expect p g

theorem Law.constant (hp : Law p) (b : ℝ) :
    FiniteMean p (fun _ => b) := hp.finite.mul_const _

theorem Law.expect_const (hp : Law p) (b : ℝ) :
    Expect p (fun _ => b) = b := by
  rw [Expect,integral_mul_const,hp.mass,one_mul]

theorem Law.mono (hp : Law p) (hf : FiniteMean p f) (hg : FiniteMean p g)
    (hle : ∀ x, f x ≤ g x) : Expect p f ≤ Expect p g :=
  integral_mono hf hg (fun x => mul_le_mul_of_nonneg_left (hle x) (hp.nn x))

theorem FiniteMean.plus (hf : FiniteMean p f) (hg : FiniteMean p g) :
    FiniteMean p (fun x => f x + g x) := by
  simp only [FiniteMean,mul_add]
  exact Integrable.add hf hg

theorem FiniteMean.minus (hf : FiniteMean p f) (hg : FiniteMean p g) :
    FiniteMean p (fun x => f x - g x) := by
  simp only [FiniteMean,mul_sub]
  exact Integrable.sub hf hg

theorem FiniteMean.scale (hf : FiniteMean p f) (b : ℝ) :
    FiniteMean p (fun x => f x*b) := by
  simp only [FiniteMean,← mul_assoc]
  exact Integrable.mul_const hf b

theorem expect_plus (hf : FiniteMean p f) (hg : FiniteMean p g) :
    Expect p (fun x => f x + g x) = Expect p f + Expect p g := by
  simp only [Expect,mul_add]
  exact integral_add hf hg

theorem expect_minus (hf : FiniteMean p f) (hg : FiniteMean p g) :
    Expect p (fun x => f x - g x) = Expect p f - Expect p g := by
  simp only [Expect,mul_sub]
  exact integral_sub hf hg

theorem expect_scale (p f : ℝ → ℝ) (b : ℝ) :
    Expect p (fun x => f x*b) = Expect p f * b := by
  simp only [Expect,← mul_assoc,integral_mul_const]

def duo (f g : ℝ → ℝ) (s t : ℝ) := (f t-f s)*(g t-g s)

def centered (p f g : ℝ → ℝ) (s : ℝ) :=
  Expect p (fun x => f x*g x) + f s*g s - f s * Expect p g - g s * Expect p f

theorem duo_eq (f g : ℝ → ℝ) (s : ℝ) :
    duo f g s = fun t => f t*g t+f s*g s-g t*f s-f t*g s := by
  funext t
  unfold duo
  ring

theorem Joint.duo (h : Joint p f g) (hp : Law p) (s : ℝ) :
    FiniteMean p (Glaze.duo f g s) := by
  rw [duo_eq]
  exact ((h.prod.plus (hp.constant _)).minus (h.second.scale _)).minus (h.first.scale _)

theorem Joint.center (h : Joint p f g) (hp : Law p) (s : ℝ) :
    Expect p (Glaze.duo f g s) = centered p f g s := by
  rw [duo_eq,expect_minus ((h.prod.plus (hp.constant _)).minus (h.second.scale _))
    (h.first.scale _),expect_minus (h.prod.plus (hp.constant _)) (h.second.scale _),
    expect_plus h.prod (hp.constant _),hp.expect_const,expect_scale,expect_scale,centered]
  ring

theorem Joint.outer (h : Joint p f g) (hp : Law p) :
    FiniteMean p (centered p f g) :=
  (((hp.constant _).plus h.prod).minus (h.first.scale _)).minus (h.second.scale _)

theorem Joint.double (h : Joint p f g) (hp : Law p) :
    Expect p (centered p f g) = 2*scatter p f g := by
  unfold centered scatter
  rw [expect_minus (((hp.constant _).plus h.prod).minus (h.first.scale _))
    (h.second.scale _),expect_minus ((hp.constant _).plus h.prod) (h.first.scale _),
    expect_plus (hp.constant _) h.prod,hp.expect_const,expect_scale,expect_scale]
  ring

theorem Law.compare (hp : Law p) (hf : Joint p f g) (hh : Joint p h k)
    (he : ∀ s t, duo f g s t ≤ duo h k s t) : scatter p f g ≤ scatter p h k := by
  have hm (s : ℝ) : centered p f g s ≤ centered p h k s := by
    rw [← hf.center hp,← hh.center hp]
    exact hp.mono (hf.duo hp s) (hh.duo hp s) (he s)
  have hw := hp.mono (hf.outer hp) (hh.outer hp) hm
  rw [hf.double hp,hh.double hp] at hw
  linarith

end Exciton.Glaze
